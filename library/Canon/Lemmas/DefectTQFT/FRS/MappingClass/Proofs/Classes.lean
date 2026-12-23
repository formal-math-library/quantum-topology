/-
The classes of isotopic isomorphisms of world sheets are the classes of marked homeomorphisms.
-/
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Curves
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Proofs.ArcRepresentative
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Proofs.Arcs
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Proofs.Smoothing

/-!
# The set of mapping classes of world sheets

The source takes the homotopy classes of the orientation preserving homeomorphisms which map each
marked arc to an arc with the same marking.  They are the classes of isotopic isomorphisms.

## Main results

* `DefectTQFT.FRS.WorldSheet.Iso.exists_equiv_quot_isIsotopic`.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function
open scoped ContDiff Manifold Topology unitInterval

noncomputable section

universe w v u

namespace DefectTQFT.FRS.WorldSheet.Iso

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A}

/-- Isotopies of isomorphisms may be made one after the other. -/
theorem IsIsotopic.trans {f g h : Iso X Y} (hfg : f.IsIsotopic g) (hgh : g.IsIsotopic h) :
    f.IsIsotopic h := by
  obtain ⟨F, rfl, rfl, hF⟩ := hfg
  obtain ⟨G, hG0, rfl, hG⟩ := hgh
  set e := (F 1).toDiffeomorph with he
  have hpt := apply_pt_eq_of_isotopy hG
  have hs : ∀ b, e.symm (Y.bdryPt ((F 1).bdryEquiv b)) = X.bdryPt b := fun b => by
    rw [← (F 1).map_bdryPt b, ← he, e.symm_apply_apply]
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun z : ℝ × Y.carrier => (e.symm.trans (G z.1).toDiffeomorph) z.2 :=
    hG.comp (contMDiff_fst.prodMk (e.symm.contMDiff.comp contMDiff_snd))
  have hbulk : ∀ t b, (G t).toDiffeomorph (X.bulkPt b) = (F 1).toDiffeomorph (X.bulkPt b) :=
    fun t b => (hpt t (.inl b)).trans (by rw [hG0]; rfl)
  have hfollow := fun t => exists_follow (F t) hψ
    (Diffeomorph.ext fun y => by
      show (G 0).toDiffeomorph (e.symm y) = y
      rw [hG0, ← he, e.apply_symm_apply])
    (fun t b => (exists_mfderiv_ratio _ _ (hbulk t) b).1)
    (fun t b => (exists_mfderiv_ratio _ _ (hbulk t) b).2)
    (fun t b => by
      obtain ⟨b, rfl⟩ := (F 1).bdryEquiv.surjective b
      refine (congrArg (G t).toDiffeomorph (hs b)).trans ((hpt t (.inr b)).trans ?_)
      rw [hG0]
      exact (F 1).map_bdryPt b)
  choose H H0 H1 _ using hfollow
  refine ⟨fun t => H t t, H0 0, eq_of_toDiffeomorph_eq ?_, ?_⟩
  · rw [H1]
    exact Diffeomorph.ext fun x => congrArg (G 1).toDiffeomorph (e.symm_apply_apply x)
  · refine (hψ.comp (contMDiff_fst.prodMk hF)).congr fun p => ?_
    rw [H1]
    rfl

/-- Isotopies of isomorphisms may be run backwards. -/
theorem IsIsotopic.symm {f g : Iso X Y} (h : f.IsIsotopic g) : g.IsIsotopic f := by
  obtain ⟨F, rfl, rfl, hF⟩ := h
  refine ⟨fun t => F (1 - t), by simp, by simp, ?_⟩
  exact hF.comp ((((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst).prodMk
    contMDiff_snd)

/-- **The classes of isotopic isomorphisms are the mapping classes.**  Let smooth arcs `α` and `β`
represent the arc germs of the insertions of `X` and `Y`; there are such arcs by
`WorldSheet.exists_arcs`.  Let `M` be the set of the orientation preserving homeomorphisms under which
each marked arc of `X` goes to an arc of `Y` with the same marking and each boundary segment of `X` to
one of `Y` with the same module.  Then the classes of isotopic isomorphisms are the homotopy classes
of `M`, for homotopies through `M` which keep every arc on an interval common to all times. -/
theorem exists_equiv_quot_isIsotopic
    {α : X.Bulk ⊕ X.Bdry → ℝ → X.carrier} {β : Y.Bulk ⊕ Y.Bdry → ℝ → Y.carrier}
    (hα : ∀ b, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α b)) (hβ : ∀ b, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (β b))
    (hα0 : ∀ b, α b 0 = Sum.elim X.bulkPt X.bdryPt b)
    (hβ0 : ∀ b, β b 0 = Sum.elim Y.bulkPt Y.bdryPt b)
    (hαv : ∀ b, ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α b) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = c • Sum.elim (fun b => tangentCoord (X.bulkVec b))
        (fun b => tangentCoord (X.bdryVec b)) b)
    (hβv : ∀ b, ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (β b) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = c • Sum.elim (fun b => tangentCoord (Y.bulkVec b))
        (fun b => tangentCoord (Y.bdryVec b)) b)
    (hαb : ∀ b s, α (.inr b) s ∈ (𝓡∂ 2).boundary X.carrier)
    (hβb : ∀ b s, β (.inr b) s ∈ (𝓡∂ 2).boundary Y.carrier)
    {M : Set (X.carrier ≃ₜ Y.carrier)} (hM : ∀ h, h ∈ M ↔
      X.orientation.HomeomorphPreserves Y.orientation h ∧
      (∃ i : X.Bulk ≃ Y.Bulk, ∀ b, (∀ᶠ s in 𝓝 0, h (α (.inl b) s) = β (.inl (i b)) s) ∧
        Y.bulkLeft (i b) = X.bulkLeft b ∧ Y.bulkRight (i b) = X.bulkRight b ∧
        Arrow.mk (Y.bulkField (i b)) = Arrow.mk (X.bulkField b)) ∧
      (∃ j : X.Bdry ≃ Y.Bdry, ∀ b, (∀ᶠ s in 𝓝 0, h (α (.inr b) s) = β (.inr (j b)) s) ∧
        Y.bdryColour (j b) = X.bdryColour b ∧ Y.bdrySource (j b) = X.bdrySource b ∧
        Y.bdryTarget (j b) = X.bdryTarget b ∧
        Arrow.mk (Y.bdryField (j b)) = Arrow.mk (X.bdryField b)) ∧
      ∀ x y, h x.1 = y.1 → Y.segmentLabel y = X.segmentLabel x) :
    ∃ e : Quot (IsIsotopic : Iso X Y → Iso X Y → Prop) ≃ Quot fun h h' : M => ∃ F : I → M, F 0 = h ∧
        F 1 = h' ∧ Continuous (fun p : I × X.carrier => (F p.1).1 p.2) ∧
        ∀ b, ∃ b', ∀ᶠ s in 𝓝 0, ∀ t, (F t).1 (α b s) = β b' s,
      ∀ (f : Iso X Y) (hf : f.toDiffeomorph.toHomeomorph ∈ M),
        e (Quot.mk _ f) = Quot.mk _ ⟨_, hf⟩ := by
  have hβinj : ∀ {b b'}, β b 0 = β b' 0 → b = b' := fun {b b'} h => Y.injective_pt (by
    rwa [hβ0, hβ0] at h)
  have hα1 : ∀ b, Continuous (α b) ∧ (∃ δ > 0, InjOn (α b) (Icc (-δ) δ)) ∧
      α b 0 = Sum.elim X.bulkPt X.bdryPt b := fun b => by
    refine ⟨(hα b).continuous, Manifold.exists_injOn_of_mfderiv_ne_zero (hα b) ?_, hα0 b⟩
    obtain ⟨c, hc, h⟩ := hαv b
    rw [h]
    rcases b with b | b
    exacts [smul_ne_zero hc.ne' (X.bulkVec_ne_zero b), smul_ne_zero hc.ne' (X.bdryVec_ne_zero b)]
  -- the homotopies
  let R : M → M → Prop := fun h h' => ∃ F : I → M, F 0 = h ∧
        F 1 = h' ∧ Continuous (fun p : I × X.carrier => (F p.1).1 p.2) ∧
        ∀ b, ∃ b', ∀ᶠ s in 𝓝 0, ∀ t, (F t).1 (α b s) = β b' s
  -- members of `M` map arcs to arcs, and homotopies that keep them stay in `M`
  have harc : ∀ h ∈ M, ∀ b, ∃ b', ∀ᶠ s in 𝓝 0, h (α b s) = β b' s := fun h hh b => by
    obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩, -⟩ := (hM h).1 hh
    rcases b with b | b
    exacts [⟨_, (hi b).1⟩, ⟨_, (hj b).1⟩]
  have hMF : ∀ F : I → X.carrier ≃ₜ Y.carrier, F 0 ∈ M →
      Continuous (fun p : I × X.carrier => F p.1 p.2) →
      (∀ b, ∃ b', ∀ᶠ s in 𝓝 0, ∀ t, F t (α b s) = β b' s) → ∀ t, F t ∈ M := fun F h0 hF hb t => by
    obtain ⟨ho, ⟨i, hi⟩, ⟨j, hj⟩, hs⟩ := (hM _).1 h0
    have key : ∀ {b b'}, (∀ᶠ s in 𝓝 0, F 0 (α b s) = β b' s) →
        ∀ᶠ s in 𝓝 0, ∀ t, F t (α b s) = β b' s := fun {b b'} h => by
      obtain ⟨b₀, h'⟩ := hb b
      obtain rfl : b₀ = b' := hβinj ((h'.self_of_nhds 0).symm.trans h.self_of_nhds)
      exact h'
    refine (hM _).2 ⟨homeomorphPreserves_of_homotopy hF ho t,
      ⟨i, fun b => ⟨(key (hi b).1).mono fun s hs => hs t, (hi b).2⟩⟩,
      ⟨j, fun b => ⟨(key (hj b).1).mono fun s hs => hs t, (hj b).2⟩⟩,
      segmentLabel_eq_of_homotopy hF (j := j) (fun t b => ?_) hs t⟩
    have h1 := (key (hj b).1).self_of_nhds t
    rwa [hα0, hβ0] at h1
  have hRrefl : ∀ h, R h h := fun h => ⟨fun _ => h, rfl, rfl, h.1.continuous.comp continuous_snd,
    fun b => (harc _ h.2 b).imp fun b' h' => h'.mono fun s hs _ => hs⟩
  have hRsymm : ∀ {h h'}, R h h' → R h' h := by
    rintro _ _ ⟨F, rfl, rfl, hF, hb⟩
    exact ⟨fun t => F (unitInterval.symm t), by simp, by simp,
      hF.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
      fun b => (hb b).imp fun b' h' => h'.mono fun s hs t => hs _⟩
  have hRtrans : ∀ {h h' h''}, R h h' → R h' h'' → R h h'' := by
    rintro _ _ _ ⟨F, rfl, rfl, hF, hb⟩ ⟨G, hG0, rfl, hG, hb'⟩
    obtain ⟨K, hK0, hK1, hK, hKr⟩ := Homeomorph.exists_trans_homotopy (F := fun t => (F t).1)
      (G := fun t => (G t).1) hF hG (congrArg Subtype.val hG0.symm)
    have hKM : ∀ t, K t ∈ M := fun t => by
      rcases hKr t with ⟨s, h⟩ | ⟨s, h⟩
      exacts [h ▸ (F s).2, h ▸ (G s).2]
    refine ⟨fun t => ⟨K t, hKM t⟩, Subtype.ext hK0, Subtype.ext hK1, hK, fun b => ?_⟩
    obtain ⟨b₁, h1⟩ := hb b
    obtain ⟨b₂, h2⟩ := hb' b
    obtain rfl : b₁ = b₂ := hβinj (by
      rw [← h1.self_of_nhds 1, ← h2.self_of_nhds 0, hG0])
    refine ⟨b₁, ?_⟩
    filter_upwards [h1, h2] with s h1 h2 t
    rcases hKr t with ⟨r, h⟩ | ⟨r, h⟩
    exacts [(congrArg (fun e : X.carrier ≃ₜ Y.carrier => e (α b s)) h.symm).trans (h1 r),
      (congrArg (fun e : X.carrier ≃ₜ Y.carrier => e (α b s)) h.symm).trans (h2 r)]
  -- isomorphisms in `M`
  have hiff : ∀ (f g : Iso X Y) (hf : f.toDiffeomorph.toHomeomorph ∈ M)
      (hg : g.toDiffeomorph.toHomeomorph ∈ M), f.IsIsotopic g ↔ R ⟨_, hf⟩ ⟨_, hg⟩ :=
    fun f g hf hg => by
    rw [isIsotopic_iff_exists_homotopy_arcs f g hα1 hαb hβ0 (harc _ hf) (harc _ hg)]
    constructor
    · rintro ⟨F, h0, h1, hF, hb, -⟩
      exact ⟨fun t => ⟨F t, hMF F (h0 ▸ hf) hF hb t⟩, Subtype.ext h0, Subtype.ext h1, hF, hb⟩
    · rintro ⟨F, h0, h1, hF, hb⟩
      exact ⟨fun t => (F t).1, congrArg Subtype.val h0, congrArg Subtype.val h1, hF, hb,
        fun t => ((hM _).1 (F t).2).2.2.2⟩
  have hto : ∀ f : Iso X Y, ∃ (g : Iso X Y) (hg : g.toDiffeomorph.toHomeomorph ∈ M),
      f.IsIsotopic g := fun f => by
    obtain ⟨g, hfg, hg⟩ := f.exists_isIsotopic_map_arcs hα hβ hα0 hβ0 hαv hβv hαb hβb
    refine ⟨g, (hM _).2 ⟨Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => g.toDiffeomorph.mdifferentiable (by simp) x) fun x _ => g.preserves x,
      ⟨g.bulkEquiv, fun b => ⟨hg (.inl b), g.bulkLeft_eq b, g.bulkRight_eq b, g.bulkField_eq b⟩⟩,
      ⟨g.bdryEquiv, fun b => ⟨hg (.inr b), g.bdryColour_eq b, g.bdrySource_eq b, g.bdryTarget_eq b,
        g.bdryField_eq b⟩⟩, g.segmentLabel_eq⟩, hfg⟩
  have hfrom : ∀ h : M, ∃ (f : Iso X Y) (hf : f.toDiffeomorph.toHomeomorph ∈ M), R h ⟨_, hf⟩ :=
    fun ⟨h, hh⟩ => by
    obtain ⟨ho, ⟨i, hi⟩, ⟨j, hj⟩, hs⟩ := (hM h).1 hh
    obtain ⟨f, F, h0, h1, hF, -, -, hb⟩ := exists_iso_homotopic_arcs ho (fun b => (hi b).2)
      (fun b => (hj b).2) hs hα hα0 hαv hαb hβ hβ0 hβv hβb fun b => by
        rcases b with b | b
        exacts [(hi b).1, (hj b).1]
    have hb' : ∀ b, ∃ b', ∀ᶠ s in 𝓝 0, ∀ t, F t (α b s) = β b' s := fun b =>
      ⟨_, hb.mono fun s hs t => hs t b⟩
    have hFM := hMF F (h0 ▸ hh) hF hb'
    exact ⟨f, h1 ▸ hFM 1, fun t => ⟨F t, hFM t⟩, Subtype.ext h0, Subtype.ext h1, hF, hb'⟩
  choose G hG hfG using hto
  have hRq : ∀ {h h'}, Quot.mk R h = Quot.mk R h' → R h h' := fun {h h'} h1 =>
    (Equivalence.eqvGen_iff ⟨hRrefl, hRsymm, hRtrans⟩).1 (Quot.eqvGen_exact h1)
  refine ⟨Equiv.ofBijective (Quot.lift (fun f => Quot.mk R ⟨_, hG f⟩) fun f f' h =>
    Quot.sound ((hiff _ _ _ _).1 ((hfG f).symm.trans (h.trans (hfG f'))))) ⟨?_, ?_⟩, fun f hf =>
      Quot.sound ((hiff _ _ _ _).1 (hfG f).symm)⟩
  · rintro ⟨f⟩ ⟨f'⟩ h
    exact Quot.sound ((hfG f).trans (((hiff _ _ _ _).2 (hRq h)).trans (hfG f').symm))
  · rintro ⟨h⟩
    obtain ⟨f, hf, h1⟩ := hfrom h
    exact ⟨Quot.mk _ f, Quot.sound (hRtrans ((hiff _ _ _ _).1 (hfG f).symm) (hRsymm h1))⟩

end DefectTQFT.FRS.WorldSheet.Iso

end
