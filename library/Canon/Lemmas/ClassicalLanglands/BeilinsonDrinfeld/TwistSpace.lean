import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.CurveChart
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.CurveFamily

/-!
# Finitely many charts of a curve with twist functions

An integral separated smooth curve over an algebraically closed field, quasi-compact, has
finitely many affine charts with coordinates, such that every tuple of rational points of a given
length lies in one chart on which the coordinate separates its values.  For every bound `L` the
charts carry finitely many functions, differing by units on overlaps, whose span contains the
powers of the coordinate up to `L`.

The charts come from general position: finitely many affine opens with disjoint finite
complements, finitely many coordinates on each, and a shift of the coordinates by one of finitely
many scalars that avoids their values.  The twist functions are the products of powers of all the
coordinates, normalised by the shifted coordinates of the other charts.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace BeilinsonDrinfeldGrassmannian

open Polynomial

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]

attribute [local instance] sectionsAlgebra functionFieldAlgebra

omit [X.Over (Spec (CommRingCat.of k))] in
/-- A morphism from the point lands in an open as soon as the image of the point does. -/
theorem top_le_preimage_iff (p : Spec (CommRingCat.of k) ⟶ X) (W : X.Opens) :
    ⊤ ≤ p ⁻¹ᵁ W ↔ p default ∈ W :=
  ⟨fun h => h trivial, fun h z _ => by rw [Subsingleton.elim z default]; exact h⟩

variable [IsAlgClosed k] [LocallyOfFiniteType (toBase k X)]

omit [IsAlgClosed k] [LocallyOfFiniteType (toBase k X)] in
/-- A rational point of the functions on an affine open comes from a rational point of the
scheme. -/
theorem exists_rationalPoint_of_algHom {U : X.Opens} (hU : IsAffineOpen U)
    (s : Γ(X, U) →ₐ[k] k) :
    ∃ (p : Spec (CommRingCat.of k) ⟶ X) (hp : p ≫ toBase k X = 𝟙 _) (hpU : ⊤ ≤ p ⁻¹ᵁ U),
      evalAt p hp U hpU = s ∧ p default = hU.fromSpec ⟨RingHom.ker s, RingHom.ker_isPrime s⟩ := by
  let φ : Γ(X, U) ⟶ CommRingCat.of k := CommRingCat.ofHom s.toRingHom
  have hdef : Spec.map φ default = (⟨RingHom.ker s, RingHom.ker_isPrime s⟩ : PrimeSpectrum Γ(X, U)) := by
    refine PrimeSpectrum.ext ?_
    generalize (default : Spec (CommRingCat.of k)) = z
    change PrimeSpectrum k at z
    show Ideal.comap s.toRingHom z.asIdeal = RingHom.ker s.toRingHom
    rw [show z.asIdeal = ⊥ from (Ideal.eq_bot_or_top _).resolve_right z.isPrime.ne_top]
    exact (RingHom.ker_eq_comap_bot _).symm
  have hpd : (Spec.map φ ≫ hU.fromSpec) default =
      hU.fromSpec ⟨RingHom.ker s, RingHom.ker_isPrime s⟩ := by
    rw [Scheme.Hom.comp_apply, hdef]
  have hp : (Spec.map φ ≫ hU.fromSpec) ≫ toBase k X = 𝟙 _ := by
    have hc : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (toBase k X).appLE ⊤ U (le_preimage_top U) ≫ φ = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext fun c => s.commutes c)
    have hc' : (toBase k X).appLE ⊤ U (le_preimage_top U) ≫ φ =
        (Scheme.ΓSpecIso (CommRingCat.of k)).hom := by
      rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of k)).inv, hc, Iso.inv_hom_id]
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec (toBase k X) (isAffineOpen_top _) hU
      (le_preimage_top U), ← Category.assoc, ← Spec.map_comp, hc', IsAffineOpen.fromSpec_top,
      Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  have hpU : ⊤ ≤ (Spec.map φ ≫ hU.fromSpec) ⁻¹ᵁ U :=
    (top_le_preimage_iff _ _).2 (by
      rw [hpd, ← SetLike.mem_coe, ← hU.range_fromSpec]
      exact Set.mem_range_self _)
  refine ⟨_, hp, hpU, algHom_eq_of_ker_eq (Ideal.ext fun a => ?_), hpd⟩
  rw [RingHom.mem_ker, ← not_iff_not, ← ne_eq, evalAt_ne_zero_iff, top_le_preimage_iff, hpd]
  show _ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  rfl

/-- Every point of a scheme of finite type over an algebraically closed field specialises to a
rational point. -/
theorem exists_rationalPoint_specializes (x : X) :
    ∃ p : Spec (CommRingCat.of k) ⟶ X, p ≫ toBase k X = 𝟙 _ ∧ x ⤳ p default := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have := finiteType_sections (k := k) hU
  obtain ⟨m, hm, hle⟩ :=
    Ideal.exists_le_maximal _ (hU.primeIdealOf ⟨x, hxU⟩).isPrime.ne_top
  obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq (k := k) m
  obtain ⟨p, hp, -, -, hpd⟩ := exists_rationalPoint_of_algHom hU φ
  refine ⟨p, hp, ?_⟩
  rw [show x = hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) from (hU.fromSpec_primeIdealOf ⟨x, hxU⟩).symm, hpd]
  exact Specializes.map ((PrimeSpectrum.le_iff_specializes _ _).1 (hle.trans hφ.ge))
    hU.fromSpec.continuous

variable [IsIntegral X] [SmoothOfRelativeDimension 1 (toBase k X)]

omit [IsAlgClosed k] in
/-- The rational points outside a non-empty open of a quasi-compact curve are finitely many. -/
theorem finite_setOf_notMem [CompactSpace X] (W : X.Opens) [Nonempty W] :
    {p : {p : Spec (CommRingCat.of k) ⟶ X // p ≫ toBase k X = 𝟙 _} | p.1 default ∉ W}.Finite := by
  classical
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => (U.1 : Set X))
    (fun U => U.1.2) fun x _ => by
      obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hxU⟩
  suffices h : ∀ U : X.affineOpens,
      {p : {p : Spec (CommRingCat.of k) ⟶ X // p ≫ toBase k X = 𝟙 _} |
        p.1 default ∈ U.1 ∧ p.1 default ∉ W}.Finite by
    refine (T.finite_toSet.biUnion fun U _ => h U).subset fun p hp => ?_
    obtain ⟨U, hU, hpU⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ (p.1 default)))
    exact Set.mem_biUnion hU ⟨hpU, hp⟩
  intro ⟨U, hU⟩
  rcases (U : Set X).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · refine Set.Finite.subset Set.finite_empty fun p hp => ?_
    exact absurd hp.1 (by simp [← SetLike.mem_coe, h])
  have : Nonempty U := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨z, hzU, hzW⟩ := nonempty_preirreducible_inter U.2 W.2 ⟨x₀, hx₀⟩ ⟨w.1, w.2⟩
  obtain ⟨a, haW, hza⟩ := hU.exists_basicOpen_le ⟨z, hzW⟩ hzU
  have ha : a ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at hza
    exact hza
  have := finiteType_sections (k := k) hU
  have hpt : ∀ s : Γ(X, U) →ₐ[k] k, RingHom.ker s ≠ ⊥ ∧ ∃ t ∈ RingHom.ker s,
      RingHom.ker s ≤ RingHom.ker s * RingHom.ker s ⊔ Ideal.span {t} := by
    intro s
    obtain ⟨p, hp, hpU, rfl, -⟩ := exists_rationalPoint_of_algHom hU s
    exact ker_evalAt_ne_bot_and_principal p hp hU hpU
  refine (Set.Finite.preimage (f := fun p : {p : {p : Spec (CommRingCat.of k) ⟶ X //
    p ≫ toBase k X = 𝟙 _} // p.1 default ∈ U} =>
      evalAt p.1.1 p.1.2 U ((top_le_preimage_iff _ _).2 p.2)) ?_
    (finite_setOf_apply_eq_zero hpt ha)).image Subtype.val |>.subset ?_
  · intro p _ q _ h
    exact Subtype.ext (Subtype.ext (eq_of_evalAt_eq _ _ hU _ _ _ _ h))
  · intro p hp
    refine ⟨⟨p, hp.1⟩, ?_, rfl⟩
    show evalAt p.1 p.2 U _ a = 0
    by_contra hne
    exact hp.2 (haW ((top_le_preimage_iff _ _).1 ((evalAt_ne_zero_iff _ _ _ _).1 hne)))

variable [IsSeparated (toBase k X)] [CompactSpace X]

/-- Finitely many affine opens such that no rational point is outside two of them. -/
theorem exists_affineOpen_family (m : ℕ) :
    ∃ W : Fin m → X.Opens, (∀ a, IsAffineOpen (W a) ∧ Nonempty (W a)) ∧
      ∀ p : Spec (CommRingCat.of k) ⟶ X, p ≫ toBase k X = 𝟙 _ →
        ∀ a b, p default ∉ W a → p default ∉ W b → a = b := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun a => a.elim0, fun _ _ a => a.elim0⟩
  | succ m ih =>
    obtain ⟨W, hW, hpW⟩ := ih
    have := fun a => (hW a).2
    have hfin := Set.finite_iUnion fun a => finite_setOf_notMem (k := k) (W a)
    have : Finite _ := hfin.to_subtype
    obtain ⟨V, hV, hne, hmem⟩ : ∃ V : X.Opens, IsAffineOpen V ∧ Nonempty V ∧
        ∀ p : Spec (CommRingCat.of k) ⟶ X, p ≫ toBase k X = 𝟙 _ → ∀ a, p default ∉ W a →
          p default ∈ V := by
      rcases Set.eq_empty_or_nonempty (⋃ a, {p : {p : Spec (CommRingCat.of k) ⟶ X //
          p ≫ toBase k X = 𝟙 _} | p.1 default ∉ W a}) with h | ⟨p₀, hp₀⟩
      · obtain ⟨V, hV, hxV, -⟩ :=
          exists_isAffineOpen_mem_and_subset (x := genericPoint X) (U := ⊤) trivial
        exact ⟨V, hV, ⟨⟨_, hxV⟩⟩, fun p hp a ha =>
          (Set.eq_empty_iff_forall_notMem.1 h ⟨p, hp⟩ (Set.mem_iUnion.2 ⟨a, ha⟩)).elim⟩
      · obtain ⟨V, hV, hpV⟩ := exists_affineOpen_mem (k := k) (ι := ↥(⋃ a, {p : {p : Spec
          (CommRingCat.of k) ⟶ X // p ≫ toBase k X = 𝟙 _} | p.1 default ∉ W a}))
          (fun p => p.1.1) fun p => p.1.2
        exact ⟨V, hV, ⟨⟨_, (top_le_preimage_iff _ _).1 (hpV ⟨p₀, hp₀⟩)⟩⟩, fun p hp a ha =>
          (top_le_preimage_iff _ _).1 (hpV ⟨⟨p, hp⟩, Set.mem_iUnion.2 ⟨a, ha⟩⟩)⟩
    refine ⟨Fin.cons V W, Fin.cases ⟨hV, hne⟩ hW, fun p hp a b ha hb => ?_⟩
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ b => exact absurd (hmem p hp b (by simpa using hb)) (by simpa using ha)
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd (hmem p hp a (by simpa using ha)) (by simpa using hb)
      | succ b => rw [hpW p hp a b (by simpa using ha) (by simpa using hb)]

omit [IsSeparated (toBase k X)] [CompactSpace X] [LocallyOfFiniteType (toBase k X)]
  [IsAlgClosed k] in
/-- A non-zero function on an affine open of an integral scheme has non-empty basic open. -/
theorem nonempty_basicOpen {U : X.Opens} {g : Γ(X, U)} (hg : g ≠ 0) : Nonempty (X.basicOpen g) := by
  by_contra h
  exact hg ((basicOpen_eq_bot_iff g).1 (eq_bot_iff.2 fun x hx => h ⟨⟨x, hx⟩⟩))

omit [IsAlgClosed k] [IsIntegral X] [SmoothOfRelativeDimension 1 (toBase k X)]
  [IsSeparated (toBase k X)] [CompactSpace X] [LocallyOfFiniteType (toBase k X)] in
/-- Restricting to a basic open that contains the points keeps their separation. -/
theorem separated_basicOpen {U : X.Opens} (g y : Γ(X, U))
    (F : Finset {p : Spec (CommRingCat.of k) ⟶ X // p ≫ toBase k X = 𝟙 _})
    (hF : ∀ p ∈ F, ⊤ ≤ p.1 ⁻¹ᵁ U) (hg : ∀ p (hp : p ∈ F), evalAt p.1 p.2 U (hF p hp) g ≠ 0)
    (hsep : ∀ p (hp : p ∈ F) q (hq : q ∈ F),
      evalAt p.1 p.2 U (hF p hp) y = evalAt q.1 q.2 U (hF q hq) y → p = q) :
    ∃ hV : ∀ p ∈ F, ⊤ ≤ p.1 ⁻¹ᵁ X.basicOpen g, ∀ p (hp : p ∈ F) q (hq : q ∈ F),
      evalAt p.1 p.2 (X.basicOpen g) (hV p hp) (X.presheaf.map (homOfLE (X.basicOpen_le g)).op y) =
        evalAt q.1 q.2 (X.basicOpen g) (hV q hq)
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op y) → p = q :=
  ⟨fun p hp => (evalAt_ne_zero_iff _ _ _ _).1 (hg p hp), fun p hp q hq h => hsep p hp q hq (by
    rwa [evalAt_map _ _ _ (hF p hp), evalAt_map _ _ _ (hF q hq)] at h)⟩

/-- Finitely many affine charts with coordinates, such that every small set of rational points
lies in one of them with the values of the coordinate separated. -/
theorem exists_chart_family (n : ℕ) :
    ∃ (N : ℕ) (W : Fin N → X.Opens) (y : ∀ h, Γ(X, W h)),
      (∀ h, IsAffineOpen (W h) ∧ Nonempty (W h)) ∧
      (∀ h, (eval₂RingHom (sectionsHom (k := k) (W h)) (y h)).Flat ∧
        (eval₂RingHom (sectionsHom (k := k) (W h)) (y h)).FormallyUnramified) ∧
      ∀ F : Finset {p : Spec (CommRingCat.of k) ⟶ X // p ≫ toBase k X = 𝟙 _},
        F.Nonempty → F.card ≤ n →
          ∃ (h : _) (hW : ∀ p ∈ F, ⊤ ≤ p.1 ⁻¹ᵁ W h), ∀ p (hp : p ∈ F) q (hq : q ∈ F),
            evalAt p.1 p.2 (W h) (hW p hp) (y h) = evalAt q.1 q.2 (W h) (hW q hq) (y h) →
              p = q := by
  classical
  obtain ⟨W₀, hW₀, hpW₀⟩ := exists_affineOpen_family (k := k) (X := X) (n + 1)
  have hA : ∀ a, IsAffineOpen (W₀ a) := fun a => (hW₀ a).1
  have := fun a => (hW₀ a).2
  have := fun a => finiteType_sections (k := k) (hA a)
  have hpt : ∀ a, ∀ s : Γ(X, W₀ a) →ₐ[k] k, RingHom.ker s ≠ ⊥ ∧ ∃ t ∈ RingHom.ker s,
      RingHom.ker s ≤ RingHom.ker s * RingHom.ker s ⊔ Ideal.span {t} := fun a s => by
    obtain ⟨p, hp, hpU, rfl, -⟩ := exists_rationalPoint_of_algHom (hA a) s
    exact ker_evalAt_ne_bot_and_principal p hp (hA a) hpU
  choose N y g hg hF using fun a => exists_coordinate_family (hpt a) n
  let J : Type := Σ a, Fin (N a)
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let W : J → X.Opens := fun j => X.basicOpen (g j.1 j.2)
  have hle : ∀ j, W j ≤ W₀ j.1 := fun j => X.basicOpen_le _
  let y' : ∀ j, Γ(X, W j) := fun j => X.presheaf.map (homOfLE (hle j)).op (y j.1 j.2)
  have hflat : ∀ j, (eval₂RingHom (sectionsHom (k := k) (W j)) (y' j)).Flat ∧
      (eval₂RingHom (sectionsHom (k := k) (W j)) (y' j)).FormallyUnramified := fun j => by
    let _ : Algebra Γ(X, W₀ j.1) Γ(X, W j) := (X.presheaf.map (homOfLE (hle j)).op).hom.toAlgebra
    have := isScalarTower_sections (k := k) (hle j) rfl
    have : IsLocalization.Away (g j.1 j.2) Γ(X, W j) :=
      (hA j.1).isLocalization_of_eq_basicOpen (g j.1 j.2) (homOfLE (hle j)) rfl
    exact (hg j.1 j.2).2 Γ(X, W j)
  refine ⟨_, fun h => W (e.symm h), fun h => y' (e.symm h),
    fun h => ⟨(hA _).basicOpen _, nonempty_basicOpen (hg _ _).1⟩, fun h => hflat _,
    fun F hne hcard => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, ∀ p ∈ F, ⊤ ≤ p.1 ⁻¹ᵁ W₀ a := by
    by_contra! hall
    choose p hpF hpa using hall
    have hinj : Function.Injective fun a => (⟨p a, hpF a⟩ : F) := fun a b h =>
      hpW₀ (p a).1 (p a).2 a b (fun h' => hpa a ((top_le_preimage_iff _ _).2 h')) fun h' =>
        hpa b ((top_le_preimage_iff _ _).2 (by
          rwa [← show p a = p b from congrArg Subtype.val h]))
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, Fintype.card_coe] at this
    omega
  let ev : F → (Γ(X, W₀ a) →ₐ[k] k) := fun p => evalAt p.1.1 p.1.2 _ (ha p.1 p.2)
  obtain ⟨b, hgb, hyb⟩ := hF a (F.attach.image ev) (hne.attach.image ev)
    (Finset.card_image_le.trans (by rwa [Finset.card_attach]))
  obtain ⟨h, hh⟩ : ∃ h, e.symm h = ⟨a, b⟩ := ⟨e ⟨a, b⟩, e.symm_apply_apply _⟩
  have hmem : ∀ p (hp : p ∈ F), ev ⟨p, hp⟩ ∈ F.attach.image ev := fun p hp =>
    Finset.mem_image_of_mem ev (Finset.mem_attach F _)
  obtain ⟨hV, hsep⟩ := separated_basicOpen (g a b) (y a b) F ha
    (fun p hp => hgb (ev ⟨p, hp⟩) (hmem p hp)) fun p hp q hq h' =>
      Subtype.ext (eq_of_evalAt_eq p.1 p.2 (hA a) q.1 q.2 (ha p hp) (ha q hq)
        (hyb (ev ⟨p, hp⟩) (hmem p hp) (ev ⟨q, hq⟩) (hmem q hq) h'))
  refine ⟨h, ?_⟩
  beta_reduce
  rw [hh]
  exact ⟨hV, hsep⟩

omit [IsAlgClosed k] [IsIntegral X] [SmoothOfRelativeDimension 1 (toBase k X)]
  [IsSeparated (toBase k X)] [CompactSpace X] [LocallyOfFiniteType (toBase k X)] in
/-- A flat unramified coordinate stays so on a basic open. -/
theorem flat_and_unramified_basicOpen {U : X.Opens} (hU : IsAffineOpen U) (g y : Γ(X, U))
    (hy : (eval₂RingHom (sectionsHom (k := k) U) y).Flat ∧
      (eval₂RingHom (sectionsHom (k := k) U) y).FormallyUnramified) :
    (eval₂RingHom (sectionsHom (k := k) (X.basicOpen g))
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op y)).Flat ∧
      (eval₂RingHom (sectionsHom (k := k) (X.basicOpen g))
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op y)).FormallyUnramified := by
  let _ : Algebra Γ(X, U) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  have : IsLocalization.Away g Γ(X, X.basicOpen g) :=
    hU.isLocalization_of_eq_basicOpen g (homOfLE (X.basicOpen_le g)) rfl
  have hcomp : eval₂RingHom (sectionsHom (k := k) (X.basicOpen g))
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op y) =
        (algebraMap Γ(X, U) Γ(X, X.basicOpen g)).comp (eval₂RingHom (sectionsHom U) y) :=
    Polynomial.ringHom_ext (fun a => by
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      exact (map_sectionsHom (X.basicOpen_le g) a).symm) (by
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      rfl)
  rw [hcomp]
  exact ⟨RingHom.Flat.comp hy.1 (RingHom.flat_algebraMap_iff.2
      (IsLocalization.flat _ (Submonoid.powers g))),
    RingHom.FormallyUnramified.stableUnderComposition _ _ hy.2
      (RingHom.formallyUnramified_algebraMap.2
        (Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers g)))⟩

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 (toBase k X)] [IsSeparated (toBase k X)]
  [CompactSpace X] [LocallyOfFiniteType (toBase k X)] in
/-- **Twist functions.**  Let `Y` be finitely many rational functions and let every chart `V j`
have one of them, `Y (T j)`, regular, as well as the inverses of all their shifts by `c j`.  Then
for every `L` the charts carry finitely many functions, differing by units on overlaps, whose
span contains the powers up to `L` of the restriction of `Y (T j)`. -/
theorem exists_twist {J B : Type*} [Fintype B] [DecidableEq B] (V : J → X.Opens)
    (hVne : ∀ j, Nonempty (V j)) (T : J → B) (Y : B → X.functionField) (c : J → k)
    (hc : ∀ j b, Y b + algebraMap k X.functionField (c j) ≠ 0)
    (yV : ∀ j, Γ(X, V j)) (hyV : ∀ j, X.germToFunctionField (V j) (yV j) = Y (T j))
    (hFS : ∀ j b, ∃ z : Γ(X, V j),
      X.germToFunctionField (V j) z = (Y b + algebraMap k X.functionField (c j))⁻¹) (L : ℕ) :
    ∃ (M : ℕ) (s : ∀ j, Fin M → Γ(X, V j)),
      (∀ j i, i ≤ L → yV j ^ i ∈ Submodule.span k (Set.range (s j))) ∧
      ∀ j j', ∃ u : Γ(X, V j ⊓ V j')ˣ, ∀ m,
        X.presheaf.map (homOfLE inf_le_left).op (s j m) =
          (u : Γ(X, V j ⊓ V j')) * X.presheaf.map (homOfLE inf_le_right).op (s j' m) := by
  classical
  let K := X.functionField
  let F : J → B → K := fun j b => (Y b + algebraMap k K (c j))⁻¹
  let S : ∀ O : X.Opens, Nonempty O → Subring K := fun O _ => (X.germToFunctionField O).hom.range
  have hres : ∀ {O O' : X.Opens} (h : Nonempty O) (h' : Nonempty O'), O ≤ O' → S O' h' ≤ S O h := by
    rintro O O' _ _ hOO' _ ⟨a, rfl⟩
    exact ⟨X.presheaf.map (homOfLE hOO').op a, germToFunctionField_map hOO' a⟩
  have halg : ∀ O h (x : k), algebraMap k K x ∈ S O h := fun O h x => by
    have := isScalarTower_functionField (k := k) O
    exact ⟨algebraMap k Γ(X, O) x, (IsScalarTower.algebraMap_apply k Γ(X, O) K x).symm⟩
  have hY : ∀ j, Y (T j) ∈ S (V j) (hVne j) := fun j => ⟨yV j, hyV j⟩
  have hFS' : ∀ j b, F j b ∈ S (V j) (hVne j) := hFS
  let D : J → K := fun j => ∏ b ∈ Finset.univ.erase (T j), (Y b + algebraMap k K (c j))
  let Φ : (B → Fin (L + 1)) → K := fun m => ∏ b, Y b ^ (m b : ℕ)
  have hD : ∀ j, D j ≠ 0 := fun j => Finset.prod_ne_zero_iff.2 fun b _ => hc _ _
  -- they are regular
  have hΦ : ∀ j m, Φ m / D j ^ L ∈ S (V j) (hVne j) := by
    intro j m
    have heq : Φ m / D j ^ L = Y (T j) ^ (m (T j) : ℕ) *
        ∏ b ∈ Finset.univ.erase (T j), Y b ^ (m b : ℕ) * F j b ^ L := by
      rw [Finset.prod_mul_distrib, ← mul_assoc,
        Finset.mul_prod_erase _ (fun b => Y b ^ (m b : ℕ)) (Finset.mem_univ (T j)), Finset.prod_pow,
        div_eq_mul_inv, ← inv_pow]
      simp only [D, F, Φ, Finset.prod_inv_distrib]
    rw [heq]
    refine mul_mem (pow_mem (hY j) _) (prod_mem fun b _ => ?_)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (m b).2)
    rw [show F j b ^ L = F j b ^ (m b : ℕ) * F j b ^ i by rw [← pow_add, ← hi], ← mul_assoc,
      ← mul_pow, show Y b * F j b = 1 - algebraMap k K (c j) * F j b from eq_sub_of_add_eq (by
        rw [← add_mul]; exact mul_inv_cancel₀ (hc _ _))]
    exact mul_mem (pow_mem (sub_mem (one_mem _) (mul_mem (halg _ _ _) (hFS' j b))) _)
      (pow_mem (hFS' j b) _)
  choose σ hσ using hΦ
  let e' : (B → Fin (L + 1)) ≃ Fin (Fintype.card (B → Fin (L + 1))) := Fintype.equivFin _
  refine ⟨_, fun j m => σ j (e'.symm m), fun j i hi => ?_, fun j j' => ?_⟩
  · -- they span the powers of the coordinate
    have := hVne j
    have := isScalarTower_functionField (k := k) (V j)
    let a : B → Fin (L + 1) → k := fun b m => if b = (T j) then (if (m : ℕ) = i then 1 else 0)
      else c j ^ (L - m) * (L.choose m : k)
    have hY' : Y (T j) ^ i * D j ^ L = ∑ m, algebraMap k K (∏ b, a b (m b)) * Φ m := by
      have hb : ∀ b, ∑ m : Fin (L + 1), algebraMap k K (a b m) * Y b ^ (m : ℕ) =
          if b = (T j) then Y b ^ i else (Y b + algebraMap k K (c j)) ^ L := by
        intro b
        by_cases hb : b = (T j)
        · rw [if_pos hb, Finset.sum_eq_single (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (L + 1))]
          · simp [a, hb]
          · intro m _ hm
            simp [a, hb, show (m : ℕ) ≠ i from fun h => hm (Fin.ext h)]
          · simp
        · rw [if_neg hb, add_pow, Finset.sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [dif_pos (Finset.mem_range.1 hm)]
          simp only [a, if_neg hb, map_mul, map_pow, map_natCast]
          ring
      calc Y (T j) ^ i * D j ^ L
          = ∏ b, if b = (T j) then Y b ^ i else (Y b + algebraMap k K (c j)) ^ L := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (T j)), if_pos rfl, ← Finset.prod_pow]
            exact congrArg _ (Finset.prod_congr rfl fun b hb' =>
              (if_neg (Finset.ne_of_mem_erase hb')).symm)
        _ = ∏ b, ∑ m : Fin (L + 1), algebraMap k K (a b m) * Y b ^ (m : ℕ) :=
            Finset.prod_congr rfl fun b _ => (hb b).symm
        _ = ∑ m, algebraMap k K (∏ b, a b (m b)) * Φ m := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_prod, Finset.prod_mul_distrib]
    have hsum : yV j ^ i = ∑ m, (∏ b, a b (m b)) • σ j m := by
      apply X.germToFunctionField_injective (V j)
      rw [map_pow, map_sum, show X.germToFunctionField (V j) (yV j) = Y (T j) from
        hyV j]
      refine mul_right_cancel₀ (pow_ne_zero L (hD j)) (hY'.trans ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def, map_mul, hσ, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero L (hD j))]
      exact congrArg (· * _) (IsScalarTower.algebraMap_apply k Γ(X, V j) K _)
    rw [hsum]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e' m, by simp⟩)
  · -- they differ by units
    have hO : Nonempty (V j ⊓ V j' : X.Opens) := by
      obtain ⟨⟨x, hx⟩⟩ := hVne j
      obtain ⟨⟨x', hx'⟩⟩ := hVne j'
      obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (V j).2 (V j').2 ⟨x, hx⟩ ⟨x', hx'⟩
      exact ⟨⟨z, hz⟩⟩
    have hq : ∀ i i' : J, Nonempty (V i ⊓ V i' : X.Opens) →
        ∀ hO, D i' / D i ∈ S (V i ⊓ V i') hO := by
      intro i i' _ hO
      have hl := hres hO (hVne i) inf_le_left
      have hr := hres hO (hVne i') inf_le_right
      have heq : D i' / D i = ∏ b, (if b = (T i') then 1 else Y b + algebraMap k K (c i')) *
          (if b = (T i) then 1 else F i b) := by
        rw [Finset.prod_mul_distrib, div_eq_mul_inv]
        simp only [D, F]
        rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const_one,
          one_mul, one_mul, Finset.filter_ne', Finset.filter_ne', Finset.prod_inv_distrib]
      rw [heq]
      refine prod_mem fun b _ => ?_
      by_cases hb' : b = (T i')
      · rw [if_pos hb', one_mul]
        split
        · exact one_mem _
        · exact hl (hFS' i b)
      by_cases hb : b = (T i)
      · rw [if_neg hb', if_pos hb, mul_one, hb]
        exact add_mem (hl (hY i)) (halg _ hO _)
      · rw [if_neg hb', if_neg hb, show (Y b + algebraMap k K (c i')) * F i b =
          1 + (algebraMap k K (c i') - algebraMap k K (c i)) * F i b by
            rw [← mul_inv_cancel₀ (hc i b)]; ring]
        exact add_mem (one_mem _) (mul_mem (sub_mem (halg _ hO _) (halg _ hO _)) (hl (hFS' i b)))
    obtain ⟨u, hu⟩ := hq j j' hO hO
    obtain ⟨v, hv⟩ : D j / D j' ∈ S (V j ⊓ V j') hO := by
      have : Nonempty (V j' ⊓ V j : X.Opens) := inf_comm (V j) (V j') ▸ hO
      exact hres hO this (le_of_eq (inf_comm _ _)) (hq j' j this this)
    have huv : IsUnit u := IsUnit.of_mul_eq_one v (X.germToFunctionField_injective _ (by
      rw [map_mul, map_one, hu, hv, div_mul_div_cancel₀ (hD j), div_self (hD j')]))
    refine ⟨(huv.pow L).unit, fun m => X.germToFunctionField_injective (V j ⊓ V j') ?_⟩
    rw [map_mul, germToFunctionField_map, germToFunctionField_map, IsUnit.unit_spec, map_pow, hu,
      hσ, hσ, div_pow]
    field_simp [hD j, hD j']

/-- **Finitely many charts with twist functions.**  Every tuple of rational points indexed by
`ι` lies in one chart with the values of the coordinate separated, the charts cover the curve,
and for every bound `L` finitely many functions on the charts, differing on overlaps by units,
span the powers up to `L` of the coordinates. -/
theorem exists_twistSpace (ι : Type*) [Finite ι] :
    ∃ (H : ℕ) (W : Fin H → X.Opens) (y : ∀ h, Γ(X, W h)),
      (∀ h, IsAffineOpen (W h)) ∧ (⨆ h, W h) = ⊤ ∧
      (∀ h, (eval₂RingHom (sectionsHom (k := k) (W h)) (y h)).Flat ∧
        (eval₂RingHom (sectionsHom (k := k) (W h)) (y h)).FormallyUnramified) ∧
      (∀ (p : ι → (Spec (CommRingCat.of k) ⟶ X)) (hp : ∀ i, p i ≫ toBase k X = 𝟙 _),
        ∃ (h : _) (hW : ∀ i, ⊤ ≤ p i ⁻¹ᵁ W h), ∀ i j,
          evalAt (p i) (hp i) (W h) (hW i) (y h) = evalAt (p j) (hp j) (W h) (hW j) (y h) →
            p i = p j) ∧
      ∀ L : ℕ, ∃ (M : ℕ) (s : ∀ h, Fin M → Γ(X, W h)),
        (∀ h j, j ≤ L → y h ^ j ∈ Submodule.span k (Set.range (s h))) ∧
        ∀ h h', ∃ u : Γ(X, W h ⊓ W h')ˣ, ∀ c,
          X.presheaf.map (homOfLE inf_le_left).op (s h c) =
            (u : Γ(X, W h ⊓ W h')) * X.presheaf.map (homOfLE inf_le_right).op (s h' c) := by
  classical
  have := Fintype.ofFinite ι
  set n := Fintype.card ι + 1 with hn
  obtain ⟨N, W, y, hW, hflat, hF⟩ := exists_chart_family (k := k) (X := X) n
  have := fun h => (hW h).2
  have := fun h => finiteType_sections (k := k) (hW h).1
  have := fun h => isScalarTower_functionField (k := k) (W h)
  have := fun h => functionField_isFractionRing_of_isAffineOpen X (W h) (hW h).1
  -- the coordinates in the function field, and scalars for which no shifted coordinate is zero
  let Y : Fin N → X.functionField := fun h => X.germToFunctionField (W h) (y h)
  obtain ⟨c, hc⟩ : ∃ c : Fin (n * N + 1) ↪ k, ∀ r b, Y b + algebraMap k _ (c r) ≠ 0 := by
    have hbad : (⋃ b, {x : k | Y b + algebraMap k X.functionField x = 0}).Finite :=
      Set.finite_iUnion fun b => Set.Subsingleton.finite fun x hx x' hx' =>
        (algebraMap k X.functionField).injective (add_left_cancel (Eq.trans hx hx'.symm))
    have := hbad.infinite_compl.to_subtype
    let c' := (Fin.valEmbedding (n := n * N + 1)).trans (Infinite.natEmbedding
      ↥(⋃ b, {x : k | Y b + algebraMap k X.functionField x = 0})ᶜ)
    exact ⟨c'.trans (Function.Embedding.subtype _), fun r b h =>
      (c' r).2 (Set.mem_iUnion.2 ⟨b, h⟩)⟩
  choose M g hg hgF using fun j : Fin N × Fin (n * N + 1) =>
    exists_denominator_family (k := k) (A := Γ(X, W j.1))
      (fun b => (Y b + algebraMap k X.functionField (c j.2))⁻¹) n
  let J : Type := Σ j : Fin N × Fin (n * N + 1), Fin (M j)
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let V : J → X.Opens := fun j => X.basicOpen (g j.1 j.2)
  have hle : ∀ j, V j ≤ W j.1.1 := fun j => X.basicOpen_le _
  have hVne : ∀ j, Nonempty (V j) := fun j => nonempty_basicOpen (hg _ _).1
  let yV : ∀ j, Γ(X, V j) := fun j => X.presheaf.map (homOfLE (hle j)).op (y j.1.1)
  have hflatV : ∀ j, (eval₂RingHom (sectionsHom (k := k) (V j)) (yV j)).Flat ∧
      (eval₂RingHom (sectionsHom (k := k) (V j)) (yV j)).FormallyUnramified := fun j =>
    flat_and_unramified_basicOpen (hW j.1.1).1 (g j.1 j.2) (y j.1.1) (hflat _)
  -- every small set of points is in a chart
  have hpts : ∀ F : Finset {p : Spec (CommRingCat.of k) ⟶ X // p ≫ toBase k X = 𝟙 _},
      F.Nonempty → F.card ≤ n →
        ∃ (j : J) (hj : ∀ p ∈ F, ⊤ ≤ p.1 ⁻¹ᵁ V j), ∀ p (hp : p ∈ F) q (hq : q ∈ F),
          evalAt p.1 p.2 (V j) (hj p hp) (yV j) = evalAt q.1 q.2 (V j) (hj q hq) (yV j) →
            p = q := by
    intro F hne hcard
    obtain ⟨h, hpW, hsep⟩ := hF F hne hcard
    let ev : F → (Γ(X, W h) →ₐ[k] k) := fun p => evalAt p.1.1 p.1.2 _ (hpW p.1 p.2)
    choose O hk ev' t hmem hevk hev ht ht0 using fun p : F =>
      exists_valuationSubring (K := X.functionField) (ev p)
        (ker_evalAt_ne_bot_and_principal p.1.1 p.1.2 (hW h).1 _).1
        (ker_evalAt_ne_bot_and_principal p.1.1 p.1.2 (hW h).1 _).2
    obtain ⟨r, hr⟩ := exists_forall_inv_mem O hk ev' hevk Y c (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right N hcard))
    have hmemF : ∀ p (hp : p ∈ F), ev ⟨p, hp⟩ ∈ F.attach.image ev := fun p hp =>
      Finset.mem_image_of_mem ev (Finset.mem_attach F _)
    obtain ⟨a, ha⟩ := hgF (h, r) (F.attach.image ev) (hne.attach.image ev)
      (Finset.card_image_le.trans (by rwa [Finset.card_attach])) (by
        intro s hs b
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨a, d, hd, hd'⟩ := (hmem p _).1 (hr p b)
        exact ⟨a, d, hd, hd'⟩)
    obtain ⟨hV, hsepV⟩ := separated_basicOpen (g (h, r) a) (y h) F hpW
      (fun p hp => ha (ev ⟨p, hp⟩) (hmemF p hp)) hsep
    exact ⟨⟨(h, r), a⟩, hV, hsepV⟩
  have hcover : (⨆ j, V j) = ⊤ := top_le_iff.1 fun x _ => by
    obtain ⟨p, hp, hxp⟩ := exists_rationalPoint_specializes (k := k) x
    obtain ⟨j, hj, -⟩ := hpts {⟨p, hp⟩} (Finset.singleton_nonempty _) (by simp [hn])
    have h1 : ⊤ ≤ p ⁻¹ᵁ V j := hj ⟨p, hp⟩ (Finset.mem_singleton_self _)
    have h2 : p default ∈ (V j : Set X) := (top_le_preimage_iff p (V j)).1 h1
    have h3 : x ∈ (V j : Set X) := hxp.mem_open (V j).isOpen h2
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨j, h3⟩
  have hFS : ∀ (j : J) b, ∃ z : Γ(X, V j), X.germToFunctionField (V j) z =
      (Y b + algebraMap k X.functionField (c j.1.2))⁻¹ := by
    intro j b
    obtain ⟨z, hz⟩ := (hg j.1 j.2).2 b
    have hu : IsUnit (X.presheaf.map (homOfLE (hle j)).op (g j.1 j.2)) :=
      RingedSpace.isUnit_res_basicOpen _ _
    refine ⟨X.presheaf.map (homOfLE (hle j)).op z * ↑hu.unit⁻¹,
      mul_right_cancel₀ ((map_ne_zero_iff _ (X.germToFunctionField_injective (W j.1.1))).2
        (hg j.1 j.2).1) (Eq.trans ?_ hz.symm)⟩
    rw [← germToFunctionField_map (hle j) (g j.1 j.2), ← map_mul, mul_assoc, IsUnit.val_inv_mul,
      mul_one, germToFunctionField_map]
    rfl
  refine ⟨_, fun h => V (e.symm h), fun h => yV (e.symm h), fun h => (hW _).1.basicOpen _,
    (e.symm.surjective.iSup_comp V).trans hcover, fun h => hflatV _, fun p hp => ?_, ?_⟩
  · obtain ⟨j, hj, hsep⟩ : ∃ (j : J) (hj : ∀ i, ⊤ ≤ p i ⁻¹ᵁ V j), ∀ i i',
        evalAt (p i) (hp i) (V j) (hj i) (yV j) = evalAt (p i') (hp i') (V j) (hj i') (yV j) →
          p i = p i' := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · obtain ⟨j, -⟩ := TopologicalSpace.Opens.mem_iSup.1
          (hcover ▸ trivial : genericPoint X ∈ ⨆ j, V j)
        exact ⟨j, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
      · obtain ⟨j, hj, hsep⟩ := hpts (Finset.univ.image fun i => ⟨p i, hp i⟩)
          (Finset.univ_nonempty.image _) (Finset.card_image_le.trans (by simp [hn]))
        exact ⟨j, fun i => hj ⟨p i, hp i⟩ (by simp), fun i i' h' =>
          congrArg Subtype.val (hsep ⟨p i, hp i⟩ (by simp) ⟨p i', hp i'⟩ (by simp) h')⟩
    obtain ⟨h, rfl⟩ := e.symm.surjective j
    exact ⟨h, hj, hsep⟩
  intro L
  obtain ⟨m, s, hs, hu⟩ := exists_twist V hVne (fun j => j.1.1) Y (fun j => c j.1.2)
    (fun j b => hc _ _) yV (fun j => germToFunctionField_map (hle j) _) hFS L
  exact ⟨m, fun h => s (e.symm h), fun h => hs _, fun h h' => hu _ _⟩

end BeilinsonDrinfeldGrassmannian
