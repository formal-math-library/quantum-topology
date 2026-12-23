import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.DetRatioTower
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.FiniteOfSeparation

/-!
# Projective coordinates from determinants

Let opens `U i` cover `Y` up to the choice of points, with maps `Φ i t : P i → Q i` of finite
projective modules over their functions, compatible locally on overlaps. An open is good for `t`
if `Φ i t` is bijective over it; on the union of these opens the determinant ratios
`det Φ u / det Φ t` glue, and they are projective coordinates once these unions cover.

## Main results

* `DetFamily.exists_isClosedImmersion`: enough families make a proper scheme projective.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
open ClassicalLanglands.Picard (detRatio)

universe u v w

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

variable {Y : Scheme.{u}}

/-- Functions on a smaller open as an algebra over those on a larger one. -/
noncomputable abbrev restrictAlgebra {U V : Y.Opens} (h : V ≤ U) : Algebra Γ(Y, U) Γ(Y, V) :=
  (Y.presheaf.map (homOfLE h).op).hom.toAlgebra

/-- The tower of three nested opens. -/
theorem isScalarTower_restrict {U V W : Y.Opens} (h : V ≤ U) (h' : W ≤ V) :
    letI := restrictAlgebra h
    letI := restrictAlgebra h'
    letI := restrictAlgebra (h'.trans h)
    IsScalarTower Γ(Y, U) Γ(Y, V) Γ(Y, W) := by
  let := restrictAlgebra h
  let := restrictAlgebra h'
  let := restrictAlgebra (h'.trans h)
  refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
  simp only [RingHom.algebraMap_toAlgebra]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The values at a point with values in a field of the functions on an open containing it. -/
noncomputable abbrev pointAlgebra {K : Type u} [Field K] (a : Spec (.of K) ⟶ Y) {V : Y.Opens}
    (h : ⊤ ≤ a ⁻¹ᵁ V) : Algebra Γ(Y, V) K :=
  ((Scheme.ΓSpecIso (.of K)).hom.hom.comp (a.appLE V ⊤ h).hom).toAlgebra

/-- The tower of a point in two nested opens. -/
theorem isScalarTower_point {K : Type u} [Field K] (a : Spec (.of K) ⟶ Y) {U V : Y.Opens}
    (h : V ≤ U) (ha : ⊤ ≤ a ⁻¹ᵁ V) :
    letI := restrictAlgebra h
    letI := pointAlgebra a ha
    letI := pointAlgebra a (ha.trans (a.preimage_mono h))
    IsScalarTower Γ(Y, U) Γ(Y, V) K := by
  let := restrictAlgebra h
  let := pointAlgebra a ha
  let := pointAlgebra a (ha.trans (a.preimage_mono h))
  refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
  simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
    ProjectiveCoordinates.appLE_res a h ha x]

/-- A family of maps between finite projective modules over the functions on opens, compatible
locally on the overlaps. -/
structure DetFamily (Y : Scheme.{u}) {ι : Type v} (U : ι → Y.Opens) (T : Type) where
  /-- The sources. -/
  P : ι → Type u
  /-- The targets. -/
  Q : ι → Type u
  [addCommGroupP : ∀ i, AddCommGroup (P i)]
  [addCommGroupQ : ∀ i, AddCommGroup (Q i)]
  [moduleP : ∀ i, Module Γ(Y, U i) (P i)]
  [moduleQ : ∀ i, Module Γ(Y, U i) (Q i)]
  [finiteP : ∀ i, Module.Finite Γ(Y, U i) (P i)]
  [finiteQ : ∀ i, Module.Finite Γ(Y, U i) (Q i)]
  [projectiveP : ∀ i, Module.Projective Γ(Y, U i) (P i)]
  [projectiveQ : ∀ i, Module.Projective Γ(Y, U i) (Q i)]
  /-- The maps. -/
  map (i : ι) (t : T) : P i →ₗ[Γ(Y, U i)] Q i
  compatible : ∀ (i j : ι) (y : Y), y ∈ U i → y ∈ U j → ∃ V : Y.Opens, y ∈ V ∧
    ∀ (W : Y.Opens) (hi : W ≤ U i) (hj : W ≤ U j), W ≤ V →
    letI := restrictAlgebra hi
    letI := restrictAlgebra hj
    ∃ (p : Γ(Y, W) ⊗[Γ(Y, U i)] P i ≃ₗ[Γ(Y, W)] Γ(Y, W) ⊗[Γ(Y, U j)] P j)
      (q : Γ(Y, W) ⊗[Γ(Y, U i)] Q i ≃ₗ[Γ(Y, W)] Γ(Y, W) ⊗[Γ(Y, U j)] Q j),
      ∀ t z, (map j t).baseChange Γ(Y, W) (p z) = q ((map i t).baseChange Γ(Y, W) z)

namespace DetFamily

variable {ι : Type v} {U : ι → Y.Opens} {T : Type} (Φ : DetFamily Y U T)

instance (i : ι) : AddCommGroup (Φ.P i) := Φ.addCommGroupP i

instance (i : ι) : AddCommGroup (Φ.Q i) := Φ.addCommGroupQ i

instance (i : ι) : Module Γ(Y, U i) (Φ.P i) := Φ.moduleP i

instance (i : ι) : Module Γ(Y, U i) (Φ.Q i) := Φ.moduleQ i

instance (i : ι) : Module.Finite Γ(Y, U i) (Φ.P i) := Φ.finiteP i

instance (i : ι) : Module.Finite Γ(Y, U i) (Φ.Q i) := Φ.finiteQ i

instance (i : ι) : Module.Projective Γ(Y, U i) (Φ.P i) := Φ.projectiveP i

instance (i : ι) : Module.Projective Γ(Y, U i) (Φ.Q i) := Φ.projectiveQ i

/-- The map `t` is bijective over the open. -/
def IsBijectiveOn (t : T) (i : ι) {V : Y.Opens} (h : V ≤ U i) : Prop :=
  letI := restrictAlgebra h
  Function.Bijective ((Φ.map i t).baseChange Γ(Y, V))

/-- The map `t` is bijective at a point with values in a field. -/
def IsBijectiveAt {K : Type u} [Field K] (t : T) (a : Spec (.of K) ⟶ Y) : Prop :=
  ∃ (i : ι) (h : ⊤ ≤ a ⁻¹ᵁ U i),
    letI := pointAlgebra a h
    Function.Bijective ((Φ.map i t).baseChange K)

/-- The union of the opens over which the map `t` is bijective. -/
def goodOpen (t : T) : Y.Opens :=
  ⨆ V : {V : Y.Opens // ∃ i, ∃ h : V ≤ U i, Φ.IsBijectiveOn t i h}, V.1

/-- The determinant of `u` over that of `t` on an open over which `t` is bijective. -/
noncomputable def localRatio {t : T} {i : ι} {V : Y.Opens} {h : V ≤ U i}
    (hb : Φ.IsBijectiveOn t i h) (u : T) : Γ(Y, V) :=
  letI := restrictAlgebra h
  detRatio ((Φ.map i t).baseChange Γ(Y, V)) hb ((Φ.map i u).baseChange Γ(Y, V))

theorem localRatio_self {t : T} {i : ι} {V : Y.Opens} {h : V ≤ U i}
    (hb : Φ.IsBijectiveOn t i h) : Φ.localRatio hb t = 1 := by
  let := restrictAlgebra h
  exact ClassicalLanglands.Picard.detRatio_self _ hb

theorem isBijectiveOn_mono {t : T} {i : ι} {V W : Y.Opens} {h : V ≤ U i}
    (hb : Φ.IsBijectiveOn t i h) (h' : W ≤ V) : Φ.IsBijectiveOn t i (h'.trans h) := by
  let := restrictAlgebra h
  let := restrictAlgebra h'
  let := restrictAlgebra (h'.trans h)
  have := isScalarTower_restrict h h'
  exact ClassicalLanglands.Picard.bijective_baseChange_of_tower Γ(Y, V) Γ(Y, W) hb

theorem map_localRatio {t : T} {i : ι} {V W : Y.Opens} {h : V ≤ U i}
    (hb : Φ.IsBijectiveOn t i h) (h' : W ≤ V) (u : T) :
    Y.presheaf.map (homOfLE h').op (Φ.localRatio hb u) =
      Φ.localRatio (Φ.isBijectiveOn_mono hb h') u := by
  let := restrictAlgebra h
  let := restrictAlgebra h'
  let := restrictAlgebra (h'.trans h)
  have := isScalarTower_restrict h h'
  exact ClassicalLanglands.Picard.algebraMap_detRatio_of_tower Γ(Y, V) Γ(Y, W) hb _

/-- Near a point of two opens, bijectivity on one gives bijectivity on the other. -/
theorem exists_isBijectiveOn_congr {t : T} {i j : ι} {V : Y.Opens} {hi : V ≤ U i}
    (hb : Φ.IsBijectiveOn t i hi) {y : Y} (hy : y ∈ V) (hj : y ∈ U j) :
    ∃ (W : Y.Opens) (hW : W ≤ U j), y ∈ W ∧ W ≤ V ∧ Φ.IsBijectiveOn t j hW := by
  obtain ⟨V', hyV', hV'⟩ := Φ.compatible i j y (hi hy) hj
  have hle : V ⊓ V' ⊓ U j ≤ V := inf_le_left.trans inf_le_left
  refine ⟨V ⊓ V' ⊓ U j, inf_le_right, ⟨⟨hy, hyV'⟩, hj⟩, hle, ?_⟩
  have hb' := Φ.isBijectiveOn_mono hb hle
  let := restrictAlgebra (hle.trans hi)
  let := restrictAlgebra (inf_le_right : V ⊓ V' ⊓ U j ≤ U j)
  obtain ⟨p, q, hpq⟩ := hV' _ (hle.trans hi) inf_le_right (inf_le_left.trans inf_le_right)
  refine (p.bijective.of_comp_iff _).1 ?_
  rw [show ⇑((Φ.map j t).baseChange Γ(Y, V ⊓ V' ⊓ U j)) ∘ ⇑p = _ from funext (hpq t)]
  exact q.bijective.comp hb'

theorem localRatio_congr {t : T} {i j : ι} {V : Y.Opens} {hi : V ≤ U i} {hj : V ≤ U j}
    (hb : Φ.IsBijectiveOn t i hi) (hb' : Φ.IsBijectiveOn t j hj) (u : T) :
    Φ.localRatio hb' u = Φ.localRatio hb u := by
  choose W hyW hW using fun y : V ↦ Φ.compatible i j y.1 (hi y.2) (hj y.2)
  refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf (fun y : V ↦ V ⊓ W y) _
    (fun y ↦ homOfLE inf_le_left) (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hx, hyW _⟩) _ _
    fun y ↦ ?_
  change Y.presheaf.map _ _ = Y.presheaf.map _ _
  rw [Φ.map_localRatio hb' inf_le_left, Φ.map_localRatio hb inf_le_left]
  let := restrictAlgebra ((inf_le_left : V ⊓ W y ≤ V).trans hi)
  let := restrictAlgebra ((inf_le_left : V ⊓ W y ≤ V).trans hj)
  obtain ⟨p, q, hpq⟩ := hW y _ (inf_le_left.trans hi) (inf_le_left.trans hj) inf_le_right
  exact ClassicalLanglands.Picard.detRatio_congr p q _ _ (hpq t) (hpq u)

theorem localRatio_mul {t u : T} {i : ι} {V : Y.Opens} {h : V ≤ U i}
    (hb : Φ.IsBijectiveOn t i h) (hu : Φ.IsBijectiveOn u i h) (l : T) :
    Φ.localRatio hb u * Φ.localRatio hu l = Φ.localRatio hb l := by
  let := restrictAlgebra h
  exact ClassicalLanglands.Picard.detRatio_mul hb hu _

theorem isBijectiveOn_iff_isUnit {t : T} {i : ι} {V : Y.Opens} {h : V ≤ U i}
    (hb : Φ.IsBijectiveOn t i h) (u : T) :
    IsUnit (Φ.localRatio hb u) ↔ Φ.IsBijectiveOn u i h := by
  let := restrictAlgebra h
  exact ClassicalLanglands.Picard.isUnit_detRatio_iff hb _

theorem le_goodOpen {t : T} {i : ι} {V : Y.Opens} {h : V ≤ U i} (hb : Φ.IsBijectiveOn t i h) :
    V ≤ Φ.goodOpen t :=
  le_iSup (fun V : {V : Y.Opens // ∃ i, ∃ h : V ≤ U i, Φ.IsBijectiveOn t i h} ↦ V.1) ⟨V, i, h, hb⟩

/-- The ratios of determinants glue. -/
theorem exists_ratio (t u : T) : ∃ r : Γ(Y, Φ.goodOpen t),
    ∀ (i : ι) (V : Y.Opens) (h : V ≤ U i) (hb : Φ.IsBijectiveOn t i h),
      Y.presheaf.map (homOfLE (Φ.le_goodOpen hb)).op r = Φ.localRatio hb u := by
  choose j hj hbj using fun V : {V : Y.Opens // ∃ i, ∃ h : V ≤ U i, Φ.IsBijectiveOn t i h} ↦ V.2
  have key : ∀ (i i' : ι) (V V' : Y.Opens) (h : V ≤ U i) (h' : V' ≤ U i')
      (hb : Φ.IsBijectiveOn t i h) (hb' : Φ.IsBijectiveOn t i' h'),
      Y.presheaf.map (homOfLE (inf_le_left : V ⊓ V' ≤ V)).op (Φ.localRatio hb u) =
        Y.presheaf.map (homOfLE (inf_le_right : V ⊓ V' ≤ V')).op (Φ.localRatio hb' u) := by
    intro i i' V V' h h' hb hb'
    rw [Φ.map_localRatio hb inf_le_left, Φ.map_localRatio hb' inf_le_right,
      Φ.localRatio_congr (Φ.isBijectiveOn_mono hb inf_le_left)
        (Φ.isBijectiveOn_mono hb' inf_le_right)]
  obtain ⟨r, hr, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf
    (fun V : {V : Y.Opens // ∃ i, ∃ h : V ≤ U i, Φ.IsBijectiveOn t i h} ↦ V.1) (Φ.goodOpen t)
    (fun V ↦ homOfLE (Φ.le_goodOpen (hbj V))) le_rfl (fun V ↦ Φ.localRatio (hbj V) u)
    fun V V' ↦ key _ _ _ _ _ _ (hbj V) (hbj V')
  refine ⟨r, fun i V h hb ↦ ?_⟩
  let V₀ : {V : Y.Opens // ∃ i, ∃ h : V ≤ U i, Φ.IsBijectiveOn t i h} := ⟨V, i, h, hb⟩
  exact (hr V₀).trans (Φ.localRatio_congr hb (hbj V₀) u)

/-- The ratio of the determinant of `u` to that of `t`. -/
noncomputable def ratio (t u : T) : Γ(Y, Φ.goodOpen t) :=
  (Φ.exists_ratio t u).choose

theorem map_ratio {t : T} {i : ι} {V : Y.Opens} {h : V ≤ U i} (hb : Φ.IsBijectiveOn t i h)
    (u : T) {hV : V ≤ Φ.goodOpen t} :
    Y.presheaf.map (homOfLE hV).op (Φ.ratio t u) = Φ.localRatio hb u :=
  (Φ.exists_ratio t u).choose_spec i V h hb

/-- The opens over which `t` is bijective cover the good open. -/
theorem exists_mem_of_mem_goodOpen {t : T} {x : Y} (hx : x ∈ Φ.goodOpen t) :
    ∃ (i : ι) (V : Y.Opens) (h : V ≤ U i), x ∈ V ∧ Φ.IsBijectiveOn t i h := by
  obtain ⟨⟨V, i, h, hb⟩, hV⟩ := Opens.mem_iSup.1 hx
  exact ⟨i, V, h, hV, hb⟩

theorem basicOpen_ratio (t u : T) :
    Y.basicOpen (Φ.ratio t u) = Φ.goodOpen t ⊓ Φ.goodOpen u := by
  refine le_antisymm (fun x hx ↦ ⟨Y.basicOpen_le _ hx, ?_⟩) fun x hx ↦ ?_
  rotate_left
  · obtain ⟨i, V, h, hV, hb⟩ := Φ.exists_mem_of_mem_goodOpen (Y.basicOpen_le _ hx)
    have hxV : x ∈ Y.basicOpen (Φ.localRatio hb u) := by
      rw [← Φ.map_ratio hb u (hV := Φ.le_goodOpen hb), Scheme.basicOpen_res]
      exact ⟨hV, hx⟩
    have hu := (Φ.isBijectiveOn_iff_isUnit
      (Φ.isBijectiveOn_mono hb (Y.basicOpen_le (Φ.localRatio hb u))) u).1 ?_
    · exact Φ.le_goodOpen hu hxV
    · rw [← Φ.map_localRatio hb (Y.basicOpen_le (Φ.localRatio hb u)) u]
      exact Y.toRingedSpace.isUnit_res_basicOpen _
  · obtain ⟨i, V, h, hV, hb⟩ := Φ.exists_mem_of_mem_goodOpen hx.1
    obtain ⟨j, W, h', hW, hu⟩ := Φ.exists_mem_of_mem_goodOpen hx.2
    obtain ⟨W', hW'i, hxW', -, hu'⟩ := Φ.exists_isBijectiveOn_congr hu hW (h hV)
    have hb' := Φ.isBijectiveOn_mono hb (inf_le_left : V ⊓ W' ≤ V)
    have hunit := (Φ.isBijectiveOn_iff_isUnit hb' u).2
      (Φ.isBijectiveOn_mono hu' (inf_le_right : V ⊓ W' ≤ W'))
    rw [← Φ.map_ratio hb' u (hV := inf_le_left.trans (Φ.le_goodOpen hb))] at hunit
    have := Y.basicOpen_of_isUnit hunit
    rw [Scheme.basicOpen_res] at this
    exact (this.ge ⟨hV, hxW'⟩).2

theorem ratio_mul (t u l : T) :
    Y.presheaf.map (homOfLE (inf_le_left : Φ.goodOpen t ⊓ Φ.goodOpen u ≤ Φ.goodOpen t)).op
        (Φ.ratio t u) *
      Y.presheaf.map (homOfLE (inf_le_right : Φ.goodOpen t ⊓ Φ.goodOpen u ≤ Φ.goodOpen u)).op
        (Φ.ratio u l) =
    Y.presheaf.map (homOfLE (inf_le_left : Φ.goodOpen t ⊓ Φ.goodOpen u ≤ Φ.goodOpen t)).op
        (Φ.ratio t l) := by
  refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf
    (fun V : {V : Y.Opens // ∃ i, ∃ h : V ≤ U i,
      Φ.IsBijectiveOn t i h ∧ Φ.IsBijectiveOn u i h} ↦ V.1) _
    (fun V ↦ homOfLE (le_inf (Φ.le_goodOpen V.2.choose_spec.choose_spec.1)
      (Φ.le_goodOpen V.2.choose_spec.choose_spec.2))) (fun x hx ↦ ?_) _ _ fun ⟨V, hV⟩ ↦ ?_
  · obtain ⟨i, V, h, hV, hb⟩ := Φ.exists_mem_of_mem_goodOpen hx.1
    obtain ⟨j, W, h', hW, hu⟩ := Φ.exists_mem_of_mem_goodOpen hx.2
    obtain ⟨W', hW'i, hxW', -, hu'⟩ := Φ.exists_isBijectiveOn_congr hu hW (h hV)
    exact Opens.mem_iSup.2 ⟨⟨V ⊓ W', i, inf_le_left.trans h, Φ.isBijectiveOn_mono hb inf_le_left,
      Φ.isBijectiveOn_mono hu' inf_le_right⟩, hV, hxW'⟩
  · obtain ⟨i, h, hb, hu⟩ := hV
    change Y.presheaf.map _ (_ * _) = Y.presheaf.map _ _
    rw [map_mul]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    rw [Φ.map_ratio hb, Φ.map_ratio hu, Φ.map_ratio hb, Φ.localRatio_mul]

/-- The projective coordinates of a family whose good opens cover. -/
noncomputable def coordinates {A : Type u} [CommRing A] (s : Y ⟶ Spec (.of A)) [Finite T] {N : ℕ}
    (e : T ≃ Fin (N + 1)) (hcover : ⨆ t, Φ.goodOpen t = ⊤) : ProjectiveCoordinates s N where
  index := T
  pivot := e
  chart := Φ.goodOpen
  iSup_chart := hcover
  ratio t l := Φ.ratio t (e.symm l)
  ratio_pivot t := by
    refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf
      (fun V : {V : Y.Opens // ∃ i, ∃ h : V ≤ U i, Φ.IsBijectiveOn t i h} ↦ V.1) _
      (fun V ↦ homOfLE (Φ.le_goodOpen V.2.choose_spec.choose_spec)) le_rfl _ _ fun ⟨V, hV⟩ ↦ ?_
    obtain ⟨i, h, hb⟩ := hV
    change Y.presheaf.map _ _ = Y.presheaf.map _ 1
    rw [Equiv.symm_apply_apply, Φ.map_ratio hb, Φ.localRatio_self, map_one]
  basicOpen_ratio t u := by
    rw [Equiv.symm_apply_apply, Φ.basicOpen_ratio]
  ratio_mul t u l := by
    rw [Equiv.symm_apply_apply]
    exact Φ.ratio_mul t u _

variable {K : Type u} [Field K]

/-- A map is bijective at a point with values in a field exactly if the point is in its good open,
when the values of the functions at the point are all of the field. -/
theorem isBijectiveAt_iff {t : T} {a : Spec (.of K) ⟶ Y} {s : Y ⟶ Spec (.of K)}
    (ha : a ≫ s = 𝟙 _) :
    Φ.IsBijectiveAt t a ↔ ⊤ ≤ a ⁻¹ᵁ Φ.goodOpen t := by
  have htop : ∀ {W : Y.Opens}, a (IsLocalRing.closedPoint K) ∈ W → ⊤ ≤ a ⁻¹ᵁ W :=
    fun hW y _ ↦ by rwa [Subsingleton.elim y (IsLocalRing.closedPoint K)]
  constructor
  · rintro ⟨i, h, hb⟩
    let := pointAlgebra a h
    have hsurj : Function.Surjective (algebraMap Γ(Y, U i) K) := fun c ↦ by
      refine ⟨baseHom s (U i) c, ?_⟩
      simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, baseHom]
      simp only [← ConcreteCategory.comp_apply, Category.assoc,
        Scheme.Hom.appLE_comp_appLE_assoc, ha]
      have h1 : (𝟙 (Spec (.of K)) : _ ⟶ _).appLE ⊤ ⊤ le_top = 𝟙 _ :=
        (Scheme.Hom.app_eq_appLE (𝟙 (Spec (.of K))) (U := ⊤)).symm.trans (Scheme.Hom.id_app ⊤)
      rw [h1, Category.id_comp, Iso.inv_hom_id, ConcreteCategory.id_apply]
    obtain ⟨f, hf, hA⟩ :=
      ClassicalLanglands.Picard.exists_ne_zero_bijective_baseChange hsurj hb
    let := restrictAlgebra (Y.basicOpen_le f)
    have hgood : Φ.IsBijectiveOn t i (Y.basicOpen_le f) :=
      hA _ (Y.toRingedSpace.isUnit_res_basicOpen f)
    refine le_trans ?_ (a.preimage_mono (Φ.le_goodOpen hgood))
    rw [Scheme.preimage_basicOpen]
    have hu : IsUnit (a.appLE (U i) ⊤ h f) :=
      (isUnit_map_iff (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv _).1
        (IsUnit.mk0 _ hf)
    rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply] at hu
    have := Scheme.basicOpen_of_isUnit _ hu
    rw [Scheme.basicOpen_res] at this
    exact this.ge.trans inf_le_right
  · intro h
    obtain ⟨i, V, hVi, hV, hb⟩ := Φ.exists_mem_of_mem_goodOpen (h (Opens.mem_top
      (IsLocalRing.closedPoint K)))
    let := restrictAlgebra hVi
    let := pointAlgebra a (htop hV)
    let := pointAlgebra a ((htop hV).trans (a.preimage_mono hVi))
    have := isScalarTower_point a hVi (htop hV)
    exact ⟨i, (htop hV).trans (a.preimage_mono hVi),
      ClassicalLanglands.Picard.bijective_baseChange_of_tower Γ(Y, V) K hb⟩

/-- Bijectivity at a point can be tested on any of the opens containing it. -/
theorem isBijectiveAt_iff_of_mem {t : T} {a : Spec (.of K) ⟶ Y} {s : Y ⟶ Spec (.of K)}
    (ha : a ≫ s = 𝟙 _) (i : ι) (h : ⊤ ≤ a ⁻¹ᵁ U i) :
    letI := pointAlgebra a h
    Φ.IsBijectiveAt t a ↔ Function.Bijective ((Φ.map i t).baseChange K) := by
  let := pointAlgebra a h
  refine ⟨fun hb ↦ ?_, fun hb ↦ ⟨i, h, hb⟩⟩
  have hmem := (Φ.isBijectiveAt_iff ha).1 hb (Opens.mem_top (IsLocalRing.closedPoint K))
  obtain ⟨j, V, hVj, hV, hbj⟩ := Φ.exists_mem_of_mem_goodOpen hmem
  obtain ⟨W, hWi, hyW, -, hi⟩ :=
    Φ.exists_isBijectiveOn_congr hbj hV (h (Opens.mem_top (IsLocalRing.closedPoint K)))
  have hle : ⊤ ≤ a ⁻¹ᵁ W := fun y _ ↦ by rwa [Subsingleton.elim y (IsLocalRing.closedPoint K)]
  let := restrictAlgebra hWi
  let := pointAlgebra a hle
  have := isScalarTower_point a hWi hle
  exact ClassicalLanglands.Picard.bijective_baseChange_of_tower Γ(Y, W) K hi

end DetFamily

/-- A proper scheme over an algebraically closed field is projective if it has families of maps
such that at each rational point some map of each family is bijective, and the maps bijective at a
point are so at only finitely many others. -/
theorem exists_isClosedImmersion_of_detFamily {k : Type u} [Field k] [IsAlgClosed k]
    (s : Y ⟶ Spec (.of k)) [IsProper s] {ι : Type v} {U : ι → Y.Opens}
    {κ : Type w} {T : κ → Type} [∀ c, Finite (T c)] [∀ c, Nonempty (T c)]
    (Φ : ∀ c, DetFamily Y U (T c))
    (hcover : ∀ (a : Spec (.of k) ⟶ Y), a ≫ s = 𝟙 _ → ∀ c, ∃ t, (Φ c).IsBijectiveAt t a)
    (hfin : ∀ a : Spec (.of k) ⟶ Y, a ≫ s = 𝟙 _ → {b : Spec (.of k) ⟶ Y | b ≫ s = 𝟙 _ ∧
      ∀ c t, (Φ c).IsBijectiveAt t a → (Φ c).IsBijectiveAt t b}.Finite) :
    ∃ (M : ℕ) (f : Y ⟶ projectiveSpaceRing M k),
      IsClosedImmersion f ∧ f ≫ projectiveSpaceToBase M k = s := by
  choose N e using fun c ↦ show ∃ N, Nonempty (T c ≃ Fin (N + 1)) by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (T c)
    cases n with
    | zero => exact (IsEmpty.false (e (Classical.arbitrary (T c)))).elim
    | succ n => exact ⟨n, ⟨e⟩⟩
  have : JacobsonSpace ↥Y := LocallyOfFiniteType.jacobsonSpace s
  have hc : ∀ c, ⨆ t, (Φ c).goodOpen t = ⊤ := fun c ↦ top_le_iff.1 fun x _ ↦ by_contra fun hx ↦ by
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
      (Z := (↑(⨆ t, (Φ c).goodOpen t) : Set Y)ᶜ) ⟨x, hx⟩
      (⨆ t, (Φ c).goodOpen t).isOpen.isClosed_compl.isLocallyClosed
    have ha := pointOfClosedPoint_comp s y hyc
    obtain ⟨t, ht⟩ := hcover _ ha c
    refine hy (Opens.mem_iSup.2 ⟨t, ?_⟩)
    have := ((Φ c).isBijectiveAt_iff ha).1 ht (Opens.mem_top (IsLocalRing.closedPoint k))
    exact pointOfClosedPoint_apply s y hyc _ ▸ this
  let E := fun c ↦ (Φ c).coordinates s (e c).some (hc c)
  have hsep : ∀ (a b : Spec (.of k) ⟶ Y) (c : κ) (t : T c), a ≫ s = 𝟙 _ → b ≫ s = 𝟙 _ →
      a ≫ (E c).toProjectiveSpace = b ≫ (E c).toProjectiveSpace →
        (Φ c).IsBijectiveAt t a → (Φ c).IsBijectiveAt t b := fun a b c t ha hb he ht ↦
    ((Φ c).isBijectiveAt_iff hb).2
      ((E c).top_le_preimage_of_eq a b t (((Φ c).isBijectiveAt_iff ha).1 ht) he)
  exact exists_isClosedImmersion_of_separates s E fun a ha ↦ (hfin a ha).subset fun b hb ↦
    ⟨hb.1, fun c t ↦ hsep a b c t ha hb.1 (hb.2 c).symm⟩

end AlgebraicGeometry
