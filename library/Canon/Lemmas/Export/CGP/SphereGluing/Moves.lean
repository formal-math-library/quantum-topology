/-
Surgery maps of the 3-sphere along isotopies and blow-ups and blow-downs of unknotted circles.
-/
import Canon.Kirby.FennRourke
import Canon.Lemmas.Export.CGP.SphereGluing.Change
import Canon.Lemmas.Export.CGP.SphereGluing.Flip
import Canon.Lemmas.Export.CGP.SphereGluing.Split
import Canon.Lemmas.Export.CGP.SphereGluing.TubeIsotopy
import Canon.Lemmas.Export.CGP.SphereGluing.Twist
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph

/-!
# Surgery maps along the steps of the calculus of Fenn and Rourke

An isotopy of framed links and the blow-up of an unknotted circle carry a surgery map along.  For
the blow-down of a circle a surgery map is carried along after an isotopy of the sphere that fixes
the link.

* `Export.SphereGluing.exists_isSurgeryMap_of_isotopicB`: along an isotopy.
* `Export.SphereGluing.exists_isSurgeryMap_blowUp`: when a circle is added.
* `Export.SphereGluing.exists_isSurgeryMap_blowDown`: when a circle is removed.
-/

open scoped Manifold ContDiff
open Metric Set Knot Manifold3

noncomputable section

namespace Export.SphereGluing

section General

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {m n : ℕ} {L : Link (𝓡 3) Y n}

/-- A surgery map serves the tube with its components renumbered and some of them reversed. -/
theorem isSurgeryMap_relabel {T : Tube L} {g : Y → M} (hg : IsSurgeryMap oY T 0 1 oM g)
    (e : Fin m ≃ Fin n) (ε : Fin m → Bool) :
    IsSurgeryMap oY (T.relabel e.toEmbedding ε) 0 1 oM g := by
  have hgd := fun {y : Y} (hy : y ∈ L.complement) => hg.contMDiffAt_preservesAt hy
  have hgi := hg.injOn
  obtain ⟨hM, hT, h, r, s, -, -, -, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  set L' := (L.sublink e.toEmbedding).reorient ε with hL'
  have hC : ∀ y, y ∈ L'.complement ↔ y ∈ L.complement := fun y => by
    simp only [Link.mem_complement]
    constructor
    · intro h i t
      have := h (e.symm i) (Link.flip (ε (e.symm i)) t)
      rw [hL'] at this
      simpa [Link.sublink, Link.reorient, Link.flip_flip] using this
    · intro h i t
      exact h (e i) _
  obtain ⟨hemb, hgs, hor⟩ := isOpenEmbedding_of_preservesAt (oY := oY) (oM := oM)
    (U := L'.complement) (f := g) (fun y hy => (hgd ((hC y).1 hy)).1)
    (fun y hy => (hgd ((hC y).1 hy)).2)
    fun x hx y hy h => hgi ((hC x).1 hx) ((hC y).1 hy) h
  have hflip : ∀ b, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Tube.flipCLE b) := fun b =>
    (Tube.flipCLE b).contDiff.contMDiff
  refine ⟨hM, fun i x => ?_, fun i p => h (e i) (Tube.flipCLE (ε i) p), r ∘ e, s ∘ e, hemb, hgs,
    hor, fun i => (hhs _).comp (hflip _), fun i x => ?_, ?_, fun i => hdet (e i),
    fun i y t u θ hy => ?_, fun i j t t' w w' he => ?_, fun i t ⟨y, hy⟩ => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (f := Tube.flipCLE (ε i)) (g := T (e i))
      (hT (e i) _) (preservesAt_flipCLE _ x) ((T.contMDiff_self _).mdifferentiableAt (by simp))
      ((hflip _).mdifferentiableAt (by simp))
  · exact Manifold.Orientation.PreservesAt.comp (f := Tube.flipCLE (ε i)) (g := h (e i))
      (hho (e i) _) (preservesAt_flipCLE _ x) ((hhs _).mdifferentiableAt (by simp))
      ((hflip _).mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun x => ?_
    rcases (hcov ▸ mem_univ x : x ∈ _ ∪ _) with ⟨⟨y, hy⟩, rfl⟩ | hx
    · exact Or.inl ⟨⟨y, (hC y).2 hy⟩, rfl⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
      refine Or.inr (mem_iUnion.2 ⟨e.symm i, Tube.flipCLE (ε (e.symm i)) p, ?_⟩)
      show h (e (e.symm i)) _ = h i p
      rw [e.apply_symm_apply, Tube.flipCLE_flipCLE]
  · have hy' := hy
    simp only [Tube.relabel_apply, Equiv.coe_toEmbedding] at hy'
    cases hb : ε i
    · simp only [hb, Tube.flipCLE_false] at hy' ⊢
      exact hglue (e i) ⟨y, (hC y).1 y.2⟩ t u θ hy'
    · simp only [hb, Tube.flipCLE_true] at hy' ⊢
      rw [← Complex.exp_conj] at hy' ⊢
      refine (hglue (e i) ⟨y, (hC y).1 y.2⟩ (-t) u (-θ) ?_).trans (congrArg _ ?_)
      · refine hy'.trans (congrArg _ (Prod.ext ?_ (congrArg Complex.exp ?_)))
        · simp only [Function.comp_apply, Pi.one_apply, Int.cast_one]
          ring
        · simp
      · simp
  · obtain ⟨hij, hw, k, hk⟩ := hinj (e i) (e j) (Tube.flipCLE (ε i) (t, w)).1
      (Tube.flipCLE (ε j) (t', w')).1 (Tube.flipCLE (ε i) (t, w)).2
      (Tube.flipCLE (ε j) (t', w')).2 he
    obtain rfl := e.injective hij
    cases hb : ε i
    · simp only [hb, Tube.flipCLE_false] at hw hk
      exact ⟨rfl, hw, k, hk⟩
    · simp only [hb, Tube.flipCLE_true] at hw hk
      exact ⟨rfl, (starRingEnd ℂ).injective hw, -k, by push_cast; linarith⟩
  · cases hb : ε i
    · simp only [hb, Tube.flipCLE_false] at hy
      exact hcore (e i) t ⟨⟨y, (hC y).1 y.2⟩, hy⟩
    · simp only [hb, Tube.flipCLE_true, map_zero] at hy
      exact hcore (e i) (-t) ⟨⟨y, (hC y).1 y.2⟩, hy⟩

/-- Two surgery maps along one tube differ by a diffeomorphism of the results. -/
theorem exists_diffeomorph_of_isSurgeryMap {T : Tube L} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {oM' : Manifold.Orientation (𝓡 3) M'} {g : Y → M} {g' : Y → M'}
    (hg : IsSurgeryMap oY T 0 1 oM g) (hg' : IsSurgeryMap oY T 0 1 oM' g') :
    ∃ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', oM.Preserves oM' φ ∧ ∀ y ∈ L.complement, φ (g y) = g' y := by
  obtain ⟨hM, -, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue, -, -⟩ := hg
  obtain ⟨hM', -, h', r', s', he', hes', heo', hhs', hho', hcov', hdet', hglue', -, -⟩ := hg'
  obtain ⟨φ, hφ, hφe⟩ := SurgeryData.exists_diffeomorph he hes heo hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue he' hes'
    heo' hhs' (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho' i x)) hcov' hdet'
    hglue'
  exact ⟨φ, hφ, fun y hy => hφe ⟨y, hy⟩⟩

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Tubes of two complementary families of components with disjoint images make up a tube. -/
theorem exists_tube_of_split {n₁ n₂ : ℕ} (f₁ : Fin n₁ ↪ Fin n) (f₂ : Fin n₂ ↪ Fin n)
    (hdisj : ∀ i j, f₁ i ≠ f₂ j) (hcover : ∀ k, (∃ i, f₁ i = k) ∨ ∃ j, f₂ j = k)
    (T₁ : Tube (L.sublink f₁)) (T₂ : Tube (L.sublink f₂))
    (hsep : ∀ i j x y, T₁ i x ≠ T₂ j y) :
    ∃ T : Tube L, (∀ i x, T (f₁ i) x = T₁ i x) ∧ ∀ j x, T (f₂ j) x = T₂ j x := by
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin n := Equiv.ofBijective (Sum.elim f₁ f₂)
    ⟨Function.Injective.sumElim f₁.injective f₂.injective hdisj,
      fun k => (hcover k).elim (fun ⟨i, hi⟩ => ⟨.inl i, hi⟩) fun ⟨j, hj⟩ => ⟨.inr j, hj⟩⟩
  let F : Fin n → ℝ × ℂ → Y := fun k p =>
    Sum.elim (fun i => T₁ i p) (fun j => T₂ j p) (e.symm k)
  have e1 : ∀ i p, F (f₁ i) p = T₁ i p := fun i p => by
    simp only [F, show e.symm (f₁ i) = .inl i from e.symm_apply_apply (.inl i)]
    rfl
  have e2 : ∀ j p, F (f₂ j) p = T₂ j p := fun j p => by
    simp only [F, show e.symm (f₂ j) = .inr j from e.symm_apply_apply (.inr j)]
    rfl
  have hall : ∀ {p : Fin n → Prop}, (∀ i, p (f₁ i)) → (∀ j, p (f₂ j)) → ∀ k, p k :=
    fun h1 h2 k => (hcover k).elim (fun ⟨i, hi⟩ => hi ▸ h1 i) fun ⟨j, hj⟩ => hj ▸ h2 j
  refine ⟨{ toFun := F
            contMDiff' := hall (fun i => ?_) fun j => ?_
            periodic' := hall (fun i t w => ?_) fun j t w => ?_
            mfderiv_injective' := hall (fun i => ?_) fun j => ?_
            injective' := hall (fun i => hall (fun i' s t w w' h => ?_) fun j' s t w w' h => ?_)
              fun j => hall (fun i' s t w w' h => ?_) fun j' s t w w' h => ?_
            core' := hall (fun i t => ?_) fun j t => ?_ }, e1, e2⟩
  · rw [funext (e1 i)]; exact T₁.contMDiff i
  · rw [funext (e2 j)]; exact T₂.contMDiff j
  · rw [e1, e1]; exact T₁.periodic i t w
  · rw [e2, e2]; exact T₂.periodic j t w
  · rw [funext (e1 i)]; exact T₁.mfderiv_injective i
  · rw [funext (e2 j)]; exact T₂.mfderiv_injective j
  · rw [e1, e1] at h
    obtain ⟨rfl, h'⟩ := T₁.injective h
    exact ⟨rfl, h'⟩
  · rw [e1, e2] at h
    exact absurd h (hsep _ _ _ _)
  · rw [e2, e1] at h
    exact absurd h.symm (hsep _ _ _ _)
  · rw [e2, e2] at h
    obtain ⟨rfl, h'⟩ := T₂.injective h
    exact ⟨rfl, h'⟩
  · rw [e1]; exact T₁.core i t
  · rw [e2]; exact T₂.core j t

end General

open Manifold3.UnknotSurgery (S3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {m n : ℕ}

/-- A diffeomorphism of the sphere that preserves orientation preserves the linking number of a
core with its parallel. -/
theorem sphereLinkingNumber_corePair_of_eq {L : Link (𝓡 3) S3 n} {L' : Link (𝓡 3) S3 m}
    {T : Tube L} {T' : Tube L'} (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    {i : Fin n} {j : Fin m} (h : ∀ p, T' j p = Φ (T i p)) :
    (T'.corePair j).sphereLinkingNumber 0 1 = (T.corePair i).sphereLinkingNumber 0 1 := by
  have : T'.corePair j = (T.corePair i).mapDiffeo Φ := Link.ext fun c t => h _
  rw [this, Link.sphereLinkingNumber_mapDiffeo _ _ hΦ]

/-- **A surgery map along an isotopy of framed links.** -/
theorem exists_isSurgeryMap_of_isotopicB {L : IntFramedLink (𝓡 3) S3 m}
    {L' : IntFramedLink (𝓡 3) S3 n} (hiso : L.IsotopicB L') {T : Tube L.toLink}
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) {g : S3 → M}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 oM g) :
    ∃ (e : Fin n ≃ Fin m) (ε : Fin n → Bool) (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
      Manifold.IsSmoothlyIsotopicRefl Φ ∧
      (∀ i t, Φ (L.toLink (e i) (Link.flip (ε i) t)) = L'.toLink i t) ∧
      (∀ i, L'.framing i = L.framing (e i)) ∧
      ∃ T' : Tube L'.toLink, (∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = L'.framing i) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) T' 0 1 oM (g ∘ Φ.symm) := by
  obtain ⟨e, ε, hL, hfr⟩ := hiso
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hL.exists_diffeomorph_family_sphere
  have hrefl : Manifold.IsSmoothlyIsotopicRefl (Ψ 1) :=
    Manifold.IsSmoothlyIsotopicRefl.of_family (Ψ := Ψ) hΨ (fun x => by rw [hΨ0]; rfl) fun _ => rfl
  have hpres := preserves_of_isotopicRefl hrefl (Manifold.sphereOrientation 3)
  have hrel := isSurgeryMap_relabel hg e ε
  let T' : Tube L'.toLink :=
    ((T.relabel e.toEmbedding ε).mapDiffeo (Ψ 1)).copy L'.toLink fun i t => (hΨ1 i t).symm
  refine ⟨e, ε, Ψ 1, hrefl, fun i t => hΨ1 i t, hfr, T', fun i => ?_, ?_⟩
  · rw [sphereLinkingNumber_corePair_of_eq (T := T.relabel e.toEmbedding ε) (T' := T') (Ψ 1)
      hpres (i := i) (j := i) fun p => rfl,
      Tube.sphereLinkingNumber_corePair_relabel, hfr, hf]
    rfl
  · refine isSurgeryMap_comp_of_eqOn hrel ?_ (Ψ 1).symm hpres.diffeomorph_symm
      fun i t w _ => (Ψ 1).symm_apply_apply _
    exact Tube.PreservesOrientation.mapDiffeo hrel.2.1 hpres

/-- Opposite full twists undo each other. -/
theorem fullTwistSphere_neg_apply (ε : ℤ) (x : S3) :
    Kirby.fullTwistSphere (-ε) (Kirby.fullTwistSphere ε x) = x := by
  rw [Kirby.fullTwistSphere_fullTwistSphere, neg_add_cancel]
  exact Subtype.ext (Kirby.fullTwist_zero x)

open SphereTube Manifold3.UnknotSurgery in
/-- **A surgery map when an unknotted circle is added.**  If `b` arises from `a` by the removal
of a circle framed `±1`, a surgery map of `b` preceded by the twists is one of `a`. -/
theorem exists_isSurgeryMap_blowUp [T2Space M] {a : IntFramedLink (𝓡 3) S3 m}
    {b : IntFramedLink (𝓡 3) S3 n} {k : Fin m} {ι : Fin n ↪ Fin m}
    {ψ : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3} (hι : range ι = {k}ᶜ) (hk : a.framing k = 1 ∨ a.framing k = -1)
    (hψ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ)
    (hψk : ∀ t : ℝ, (ψ (a.toLink k t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos t, Real.sin t, 0, 0])
    (hb : ∀ i : Fin n,
      (∀ t : ℝ, (b.toLink i t : EuclideanSpace ℝ (Fin 4)) =
        Kirby.fullTwist (-a.framing k) (ψ (a.toLink (ι i) t))) ∧
      b.framing i =
        a.framing (ι i) - a.framing k * a.toLink.sphereLinkingNumber (ι i) k ^ 2)
    {T : Tube b.toLink} (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = b.framing i)
    {g : S3 → M} (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 oM g) :
    ∃ T' : Tube a.toLink, (∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = a.framing i) ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) T' 0 1 oM
        fun y => g (Kirby.fullTwistSphere (-a.framing k) (ψ y)) := by
  set ε := a.framing k with hε
  set A := a.toLink.mapDiffeo ψ with hAdef
  have hAk : ∀ t, (A k t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] := hψk
  have hιk : ∀ i, ι i ≠ k := fun i h => by
    have : ι i ∈ range ι := mem_range_self i
    rw [hι] at this
    exact this h
  let ek : Fin 1 ↪ Fin m := ⟨fun _ => k, fun _ _ _ => Subsingleton.elim _ _⟩
  have hcover : ∀ l, (∃ i, ek i = l) ∨ ∃ j, ι j = l := fun l => by
    by_cases h : l = k
    · exact Or.inl ⟨0, h.symm⟩
    · exact Or.inr (show l ∈ range ι by rw [hι]; exact h)
  have hgc : ∀ i t, A (ι i) t ∈ greatCircle.complement := fun i t =>
    Kirby.mem_complement_greatCircle_of_notMem_range hAk
      fun ⟨t', h⟩ => hιk i (A.injective h).1.symm
  have hbA : ∀ i t, b.toLink i t = Kirby.fullTwistSphere (-ε) (A (ι i) t) := fun i t =>
    Subtype.ext ((hb i).1 t)
  have hbg : ∀ i t, b.toLink i t ∈ greatCircle.complement := fun i t => by
    rw [hbA, Kirby.fullTwistSphere_eq_twistMap _ ⟨_, hgc i t⟩]
    exact twistMap_mem_complement _ _
  have hback : ∀ i t, Kirby.fullTwistSphere ε (b.toLink i t) = A (ι i) t := fun i t => by
    have := fullTwistSphere_neg_apply (-ε) (A (ι i) t)
    rw [neg_neg] at this
    rw [hbA, this]
  -- neighbourhoods that separate the circle from the other components
  obtain ⟨U, V, hU, hV, hkU, hoV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (A.isCompact_range k)
      (isCompact_iUnion fun i => A.isCompact_range (ι i))
      (disjoint_iUnion_right.2 fun i => Set.disjoint_left.2 fun x ⟨t, h1⟩ ⟨t', h2⟩ =>
        hιk i (A.injective (h2.trans h1.symm)).1)
  -- thin the tube of `b`
  have hVopen : IsOpen {y : S3 | y ∈ greatCircle.complement ∧ Kirby.fullTwistSphere ε y ∈ V} :=
    ContinuousOn.isOpen_inter_preimage (fun x hx =>
      (Kirby.contMDiffAt_fullTwistSphere ε hx).continuousAt.continuousWithinAt)
      greatCircle.complement.isOpen hV
  obtain ⟨σ, hσ, hσV⟩ := exists_squeeze_subset T (fun _ => hVopen) fun i t =>
    ⟨hbg i t, hback i t ▸ hoV (mem_iUnion.2 ⟨i, t, rfl⟩)⟩
  have hg₁ := isSurgeryMap_squeeze hg σ hσ
  set T₁ := T.squeeze σ hσ with hT₁
  have hTo : T₁.PreservesOrientation (Manifold.sphereOrientation 3) :=
    preservesOrientation_squeeze hg.2.1 σ hσ
  -- the standard tube of the circle, thinned
  obtain ⟨σ', hσ', hσU⟩ := exists_squeeze_subset (tube ε) (fun _ => hU) fun i t =>
    hkU ⟨t, Subtype.ext ((hAk t).trans (coe_greatCircle i t).symm)⟩
  have hc := isSurgeryMap_squeeze (isSurgeryMap_circleTwist hk) σ' hσ'
  let Tk : Tube (A.sublink ek) := ((tube ε).squeeze σ' hσ').copy (A.sublink ek) fun i t =>
    Subtype.ext ((hAk t).trans (coe_greatCircle i t).symm)
  -- the twisted tube of the other components
  obtain ⟨K₁, TK, hTK⟩ := (isSurgeryMap_circleTwist (ε := -ε) (by omega)).exists_tube T₁
    fun i x => (hσV i x).1
  have hTK' : ∀ i x, TK i x = Kirby.fullTwistSphere ε (T₁ i x) := fun i x => by
    rw [hTK, neg_neg]
  have hK₁ : ∀ i t, A (ι i) t = K₁ i t := fun i t => by
    rw [← TK.core, hTK', T₁.core, hback]
  let To : Tube (A.sublink ι) := TK.copy (A.sublink ι) hK₁
  obtain ⟨B, hB1, hB2⟩ := exists_tube_of_split ek ι (fun _ j => (hιk j).symm) hcover Tk To
    fun i j x y h => Set.disjoint_left.1 hUV (hσU i x)
      (show Tk i x ∈ V by rw [h]; show TK j y ∈ V; rw [hTK']; exact (hσV j y).2)
  have hBo : B.PreservesOrientation (Manifold.sphereOrientation 3) := fun l => by
    rcases hcover l with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [funext (hB1 i)]
      exact hc.2.1 i
    · rw [funext (hB2 j), show (To j : ℝ × ℂ → S3) = Kirby.fullTwistSphere ε ∘ T₁ j from
        funext (hTK' j)]
      exact fun x => Manifold.Orientation.PreservesAt.comp
        (Kirby.preservesAt_fullTwistSphere ε _ (hσV j x).1) (hTo j x)
        ((Kirby.contMDiffAt_fullTwistSphere ε (hσV j x).1).mdifferentiableAt (by simp))
        ((T₁.contMDiff_self j).mdifferentiableAt (by simp))
  have hgT₁ : IsSurgeryMap (Manifold.sphereOrientation 3) Tk 0 1 (Manifold.sphereOrientation 3)
      (Kirby.fullTwistSphere (-ε)) := hc.of_equiv Tk (Equiv.refl _) fun _ _ => rfl
  have hsplit : IsSurgeryMap (Manifold.sphereOrientation 3) B 0 1 oM
      (g ∘ Kirby.fullTwistSphere (-ε)) :=
    isSurgeryMap_of_split ek ι (fun _ j => (hιk j).symm) hcover (T₁ := Tk)
      (fun i x => (hB1 i x).symm) (fun j x => by
        rw [hB2]
        show T₁ j x = Kirby.fullTwistSphere (-ε) (TK j x)
        rw [hTK', fullTwistSphere_neg_apply]) hBo hgT₁ hg₁
  have hψ' := hψ.diffeomorph_symm
  let T' : Tube a.toLink := (B.mapDiffeo ψ.symm).copy a.toLink fun i t =>
    (ψ.symm_apply_apply _).symm
  refine ⟨T', fun l => ?_, isSurgeryMap_comp_of_eqOn (T := T') hsplit
    (fun l => Tube.PreservesOrientation.mapDiffeo hBo hψ' l) ψ hψ
    fun i t w _ => ψ.apply_symm_apply _⟩
  rw [sphereLinkingNumber_corePair_of_eq (T := B) ψ.symm hψ' (i := l) fun p => rfl]
  rcases hcover l with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have e : B.corePair (ek i) = ((tube ε).squeeze σ' hσ').corePair i :=
      Link.ext fun c t => hB1 i _
    rw [e, sphereLinkingNumber_corePair_squeeze _ (fun i => preserves_sphereOrientation ε i)
      σ' hσ', Fin.fin_one_eq_zero i, sphereLinkingNumber_corePair_tube]
    rfl
  · have h := sphereLinkingNumber_corePair_twistTube B hAk hιk (m := -ε) T₁ (fun i p => by
      rw [hB2]
      show T₁ i p = Kirby.fullTwistSphere (-ε) (TK i p)
      rw [hTK', fullTwistSphere_neg_apply]) j
    rw [hT₁, sphereLinkingNumber_corePair_squeeze _ hg.2.1 σ hσ, hf, (hb j).2,
      Link.sphereLinkingNumber_mapDiffeo _ _ hψ] at h
    linarith

/-- **A surgery map when an unknotted circle is removed.**  If `b` arises from `a` by the removal
of a circle framed `±1`, then, after an isotopy of the sphere that fixes `a`, a surgery map of `a`
is a surgery map of `b` preceded by the twists. -/
theorem exists_isSurgeryMap_blowDown {a : IntFramedLink (𝓡 3) S3 m}
    {b : IntFramedLink (𝓡 3) S3 n} {k : Fin m} {ι : Fin n ↪ Fin m}
    {ψ : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3} (hι : range ι = {k}ᶜ) (hk : a.framing k = 1 ∨ a.framing k = -1)
    (hψ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ)
    (hψk : ∀ t : ℝ, (ψ (a.toLink k t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos t, Real.sin t, 0, 0])
    (hb : ∀ i : Fin n,
      (∀ t : ℝ, (b.toLink i t : EuclideanSpace ℝ (Fin 4)) =
        Kirby.fullTwist (-a.framing k) (ψ (a.toLink (ι i) t))) ∧
      b.framing i =
        a.framing (ι i) - a.framing k * a.toLink.sphereLinkingNumber (ι i) k ^ 2)
    {T : Tube a.toLink} (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = a.framing i)
    {g : S3 → M} (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 oM g) :
    ∃ (Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (g' : S3 → M),
      Manifold.IsSmoothlyIsotopicRefl Ξ ∧ (∀ i t, Ξ (a.toLink i t) = a.toLink i t) ∧
      (∃ T' : Tube a.toLink, (∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = a.framing i) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) T' 0 1 oM (g ∘ Ξ)) ∧
      (∃ T' : Tube b.toLink, (∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = b.framing i) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) T' 0 1 oM g') ∧
      ∀ y ∈ a.toLink.complement,
        g' (Kirby.fullTwistSphere (-a.framing k) (ψ y)) = g (Ξ y) := by
  obtain ⟨Tb, hTb, hfb⟩ :=
    Tube.exists_preservesOrientation_sphereLinkingNumber_eq b.toLink b.framing
  obtain ⟨oN, hN⟩ := exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) Tb hTb
    (p := (0 : Fin n → ℤ)) (q := 1) (r := fun _ => -1) (s := 0) fun i => by simp
  obtain ⟨gN, hgN⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  have := hgN.1
  obtain ⟨Ta, hfa, hga⟩ := exists_isSurgeryMap_blowUp hι hk hψ hψk hb hfb hgN
  obtain ⟨Ξ, hΞ, hΞT⟩ := exists_isotopicRefl_tube Ta T hga.2.1 hg.2.1 fun i => by
    rw [hfa, hf]
  have hgΞ : IsSurgeryMap (Manifold.sphereOrientation 3) Ta 0 1 oM (g ∘ Ξ) :=
    isSurgeryMap_comp_of_eqOn hg hga.2.1 Ξ
      (preserves_of_isotopicRefl hΞ (Manifold.sphereOrientation 3)) hΞT
  obtain ⟨D, hD, hDg⟩ := exists_diffeomorph_of_isSurgeryMap hga hgΞ
  refine ⟨Ξ, fun y => D (gN y), hΞ, fun i t => ?_, ⟨Ta, hfa, hgΞ⟩,
    ⟨Tb, hfb, hgN.comp_diffeomorph D hD⟩, fun y hy => hDg y hy⟩
  rw [← Ta.core i t, hΞT i t 0 (by simp), T.core, Ta.core]

end Export.SphereGluing
