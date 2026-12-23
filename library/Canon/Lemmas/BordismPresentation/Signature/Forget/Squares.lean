/-
Isomorphisms between composites with cylinders which follow the collar lines.
-/
import Canon.Lemmas.Bordism.Oriented.LineSquares
import Canon.Lemmas.Bordism.Oriented.UnitorFibres

/-!
# Uniqueness of the isomorphisms behind squares

Two isomorphisms of bordisms which agree outside a compact part of the two collars and carry each
of its points to points of one collar line have the same class.  Hence two isomorphisms from
`f ≫ companion ψ` to `companion φ ≫ g` which follow the lines and agree on `f` away from its
collars have the same class.

## Main results

* `BordismB.TwoBordism.Class.ofDiffeo_eq_of_collarLines`.
* `Oriented.CobBicat.ofDiffeo_eq_of_squareLines`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold CategoryTheory Bicategory

noncomputable section

namespace Unoriented.BordismB.TwoBordism.Class

variable {m : ℕ} {M N : ClosedManifold m} {W Z : BordismB M N}

/-- Two isomorphisms which agree outside a compact set that the first carries into the collars,
and which carry every point to one collar line, have the same class. -/
theorem ofDiffeo_eq_of_collarLines (p p' : CollarDiffeo Z W) {C : Set Z.carrier} (hC : IsCompact C)
    (hpC : p '' C ⊆ range W.inCollar ∪ range W.outCollar) (hout : ∀ z, z ∉ C → p' z = p z)
    (hline : ∀ z, p' z = p z ∨
      (∃ t t' x, p z = W.inCollar (t, x) ∧ p' z = W.inCollar (t', x)) ∨
      ∃ t t' y, p z = W.outCollar (t, y) ∧ p' z = W.outCollar (t', y)) :
    ofDiffeo p' = ofDiffeo p := by
  let f : EuclideanHalfSpace 1 × (M.sum N).carrier → W.carrier :=
    Sum.elim W.inCollar W.outCollar ∘ Equiv.prodSumDistrib _ M.carrier N.carrier
  have hf : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ f := by
    rintro ⟨t, x | x⟩
    · exact Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl
        (W.isLocalDiffeomorph_inCollar (t, x))
    · exact Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr
        (W.isLocalDiffeomorph_outCollar (t, x))
  have hinj : Injective f :=
    (W.injective_inCollar.sumElim W.injective_outCollar W.inCollar_ne_outCollar).comp
      (Equiv.injective _)
  have hemb : Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj hf.isOpenMap
  have hrange : range W.inCollar ∪ range W.outCollar ⊆ range f := by
    rintro w (⟨⟨t, x⟩, rfl⟩ | ⟨⟨t, x⟩, rfl⟩)
    · exact ⟨(t, Sum.inl x), rfl⟩
    · exact ⟨(t, Sum.inr x), rfl⟩
  have hK : IsCompact (f ⁻¹' (p '' C)) := by
    rw [hemb.isEmbedding.isCompact_iff, image_preimage_eq_of_subset (hpC.trans hrange)]
    exact hC.image p.toDiffeomorph.continuous
  obtain ⟨T, hT⟩ := (hK.image (continuous_halfLineCoord.comp continuous_fst)).bddAbove
  have hoff : ∀ w, w ∉ p '' C → p' (p.symm w) = w := fun w hw =>
    (hout _ fun hz => hw ⟨_, hz, p.apply_symm_apply w⟩).trans (p.apply_symm_apply w)
  obtain ⟨ε₁, hε₁, hin⟩ := (p.symm.trans p').inCollar
  obtain ⟨ε₂, hε₂, hou⟩ := (p.symm.trans p').outCollar
  refine ofDiffeo_eq_of_symm_trans (Class.mk_mappingCylinder_of_collar_fibres W hf hinj
    (p.symm.trans p').toDiffeomorph
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩ (fun q => ?_) (T := T + 1) (fun w hw => ?_) _ _)
  · rintro ⟨t, x | x⟩ ht
    · exact hin (t, x) (lt_of_lt_of_le ht (min_le_left _ _))
    · exact hou (t, x) (lt_of_lt_of_le ht (min_le_right _ _))
  · have hw : p (p.symm (f q)) = f q := p.apply_symm_apply _
    rcases hline (p.symm (f q)) with h | ⟨t, t', x, h, h'⟩ | ⟨t, t', x, h, h'⟩
    · exact ⟨q.1, h.trans hw⟩
    · obtain rfl : q = (t, Sum.inl x) := hinj (hw.symm.trans h)
      exact ⟨t', h'⟩
    · obtain rfl : q = (t, Sum.inr x) := hinj (hw.symm.trans h)
      exact ⟨t', h'⟩
  · refine hoff w fun hwC => hw ?_
    obtain ⟨q, rfl⟩ := (hpC.trans hrange) hwC
    exact ⟨q, lt_of_le_of_lt (hT (mem_image_of_mem _ hwC)) (by linarith), rfl⟩

end Unoriented.BordismB.TwoBordism.Class

namespace BordismB.TwoBordism.Class

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W Z : BordismB M N}

/-- Two isomorphisms of oriented bordisms which agree outside a compact set that the first
carries into the collars, and which carry every point to one collar line, have the same class. -/
theorem ofDiffeo_eq_of_collarLines (p p' : CollarDiffeo Z W) {C : Set Z.carrier} (hC : IsCompact C)
    (hpC : p '' C ⊆ range W.inCollar ∪ range W.outCollar) (hout : ∀ z, z ∉ C → p' z = p z)
    (hline : ∀ z, p' z = p z ∨
      (∃ t t' x, p z = W.inCollar (t, x) ∧ p' z = W.inCollar (t', x)) ∨
      ∃ t t' y, p z = W.outCollar (t, y) ∧ p' z = W.outCollar (t', y)) :
    ofDiffeo p' = ofDiffeo p :=
  ofDiffeo_eq_of_forget (Unoriented.BordismB.TwoBordism.Class.ofDiffeo_eq_of_collarLines
    p.forget p'.forget hC hpC hout hline)

end BordismB.TwoBordism.Class

namespace Oriented.CobBicat

open BordismB BordismB.TwoBordism

variable {m : ℕ} {X X' Y Y' : CobBicat m}

/-- **Uniqueness of squares.**  Two isomorphisms from `f ≫ companion ψ` to `companion φ ≫ g` which
carry the collar lines of `f`, continued through the segments, into the collar lines of `g`,
continued back through the segments, and which agree on the points of `f` outside a width of its
collars, have the same class. -/
theorem ofDiffeo_eq_of_squareLines {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (Θ Θ' : CollarDiffeo (M := X.as) (N := Y'.as) (f ≫ companion ψ) (companion φ ≫ g))
    (hΘ : IsLineMap
      ((bicategoryCells m).compLines (f := f) (g := companion ψ) (collarLines (S := f))
        (productLines (S := companion ψ)))
      ((bicategoryCells m).compLines (f := companion φ) (g := g)
        (productLines (S := companion φ)) (collarLines (S := g))) Θ)
    (hΘ' : IsLineMap
      ((bicategoryCells m).compLines (f := f) (g := companion ψ) (collarLines (S := f))
        (productLines (S := companion ψ)))
      ((bicategoryCells m).compLines (f := companion φ) (g := g)
        (productLines (S := companion φ)) (collarLines (S := g))) Θ') {ε : ℝ}
    (heq : ∀ w, w ∉ BordismB.inCollar (M := X.as) (N := Y.as) f '' {q | q.1.1 0 < ε} →
      w ∉ BordismB.outCollar (M := X.as) (N := Y.as) f '' {q | q.1.1 0 < ε} →
      Θ' (glueL f (companion ψ) w) = Θ (glueL f (companion ψ) w)) :
    Class.ofDiffeo Θ' = Class.ofDiffeo Θ := by
  obtain ⟨σ, β, b₁, b₂, b₃⟩ := exists_leftUnitDiffeo_form (M := X'.as) (N := Y'.as) g one_pos
  let Q := (glueDiffeo (companionDiffeo φ) (CollarDiffeo.refl g)).trans
    ((leftUnitDiffeo (M := X'.as) (N := Y'.as) g 1 one_pos).relabelIn φ)
  have hQl : ∀ c, Q (glueL (companion φ) g c) = BordismB.inCollar (M := X'.as) (N := Y'.as) g
      (β (cylinderDiffeomorph X.as c).1, φ.1 (foot φ c)) := fun c => by
    refine ((congrArg (leftUnitDiffeo (M := X'.as) (N := Y'.as) g 1 one_pos).toDiffeomorph
      (glueDiffeo_glueL (companionDiffeo φ) (CollarDiffeo.refl g) c)).trans (b₁ _)).trans ?_
    refine congrArg (BordismB.inCollar (M := X'.as) (N := Y'.as) g) ?_
    obtain ⟨⟨u, x⟩, rfl⟩ := (cylinderDiffeomorph X.as).symm.surjective c
    have hc : cylinderDiffeomorph X'.as (companionDiffeo φ ((cylinderDiffeomorph X.as).symm (u, x)))
        = (u, φ.1 x) := by
      change cylinderDiffeomorph X'.as (cylinderCongrDiffeomorph φ.1
        ((cylinderDiffeomorph X.as).symm (u, x))) = _
      rw [cylinderCongrDiffeomorph_apply]
      exact (cylinderDiffeomorph X'.as).apply_symm_apply _
    refine (congrArg (fun q : Set.Icc (0 : ℝ) 1 × X'.as.carrier => (β q.1, q.2)) hc).trans ?_
    exact congrArg (fun q : Set.Icc (0 : ℝ) 1 × X.as.carrier => (β q.1, φ.1 q.2))
      ((cylinderDiffeomorph X.as).apply_symm_apply (u, x)).symm
  have hQr : ∀ q, Q (glueR (companion φ) g q) =
      leftUnitDiffeo (M := X'.as) (N := Y'.as) g 1 one_pos
        (glueR (BordismB.cylinder X'.as) g q) := fun q =>
    congrArg (leftUnitDiffeo (M := X'.as) (N := Y'.as) g 1 one_pos).toDiffeomorph
      (glueDiffeo_glueR (companionDiffeo φ) (CollarDiffeo.refl g) q)
  -- the lines of the target go to collar lines
  have hQ : ∀ r e, (bicategoryCells m).compLines (f := companion φ) (g := g)
      (productLines (S := companion φ)) (collarLines (S := g)) r e →
      collarLines (S := BordismB.readIn g φ) (Q r) e := by
    rintro r (x | y) h
    · rcases h with ⟨c, rfl, hc⟩ | ⟨q, y, rfl, ⟨t, rfl⟩, c, hc, hc'⟩
      · have hx := Sum.inl.inj (((productLines_companion _ _ _).1 hc).resolve_right Sum.inl_ne_inr)
        exact ⟨β (cylinderDiffeomorph X.as c).1, (hQl c).trans (by rw [← hx]; rfl)⟩
      · have hx := Sum.inl.inj (((productLines_companion _ _ _).1 hc).resolve_right Sum.inl_ne_inr)
        have hy := Sum.inr.inj (((productLines_companion _ _ _).1 hc').resolve_left Sum.inr_ne_inl)
        subst hx hy
        exact ⟨σ t, (hQr _).trans (b₂ t _)⟩
    · rcases h with ⟨q, rfl, ⟨t, rfl⟩⟩ | ⟨c, x, rfl, -, q, hq, hq'⟩
      · refine ⟨t, (hQr _).trans (b₃ _ fun ⟨a, _, ha⟩ => ?_)⟩
        exact Set.disjoint_left.1 (BordismB.disjoint_range (M := X'.as) (N := Y'.as) g)
          ⟨a, ha⟩ ⟨_, rfl⟩
      · exact absurd ⟨hq, hq'⟩ (not_collarLines_inl_inr _ _ _ _)
  -- the compact set on which the two isomorphisms may differ
  let A : Set (BordismB.carrier f) :=
    BordismB.inCollar (M := X.as) (N := Y.as) f '' {q | q.1.1 0 ≤ ε} ∪
      BordismB.outCollar (M := X.as) (N := Y.as) f '' {q | q.1.1 0 ≤ ε}
  have hcpt : ∀ V : ClosedOrientedManifold m,
      IsCompact {q : EuclideanHalfSpace 1 × V.carrier | q.1.1 0 ≤ ε} := fun V => by
    rw [show {q : EuclideanHalfSpace 1 × V.carrier | q.1.1 0 ≤ ε} =
      {t : EuclideanHalfSpace 1 | halfLineCoord t ≤ ε} ×ˢ (univ : Set V.carrier) from
        ext fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩]
    refine IsCompact.prod ?_ isCompact_univ
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := ε)).image continuous_halfLineMk).of_isClosed_subset
      (isClosed_le continuous_halfLineCoord continuous_const) fun t ht => ?_
    exact ⟨halfLineCoord t, ⟨halfLineCoord_nonneg t, ht⟩, halfLineMk_coord t⟩
  let C : Set (BordismB.carrier (f ≫ companion ψ)) :=
    glueL f (companion ψ) '' A ∪ range (glueR f (companion ψ))
  have hC : IsCompact C := by
    refine IsCompact.union (IsCompact.image ?_ (isGluing_glueL_glueR _ _).continuous_left)
      (isCompact_range (isGluing_glueL_glueR _ _).continuous_right)
    exact ((hcpt _).image (BordismB.isOpenEmbedding_inCollar (M := X.as)
        (N := Y.as) f).continuous).union
      ((hcpt _).image (BordismB.isOpenEmbedding_outCollar (M := X.as) (N := Y.as) f).continuous)
  have hlineC : ∀ z ∈ C, ∃ e, (bicategoryCells m).compLines (f := f) (g := companion ψ)
      (collarLines (S := f)) (productLines (S := companion ψ)) z e := by
    rintro z (⟨w, ⟨⟨t, x⟩, -, rfl⟩ | ⟨⟨t, y⟩, -, rfl⟩, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨Sum.inl x, Or.inl ⟨_, rfl, t, rfl⟩⟩
    · obtain ⟨c, hc⟩ := exists_foot ψ y
      exact ⟨Sum.inr (ψ.1 y), Or.inr ⟨_, y, rfl, ⟨t, rfl⟩, c,
        (productLines_companion _ _ _).2 (Or.inl (congrArg Sum.inl hc.symm)),
        (productLines_companion _ _ _).2 (Or.inr (congrArg (Sum.inr ∘ ψ.1) hc.symm))⟩⟩
    · exact ⟨Sum.inr (ψ.1 (foot ψ c)),
        Or.inl ⟨c, rfl, (productLines_companion _ _ _).2 (Or.inr rfl)⟩⟩
  have hout : ∀ z, z ∉ C → Θ' z = Θ z := fun z hz => by
    rcases glue_cases f (companion ψ) z with ⟨w, rfl⟩ | ⟨c, rfl⟩
    · exact heq w
        (fun ⟨q, hq, e⟩ => hz (Or.inl ⟨w, Or.inl ⟨q, show q.1.1 0 ≤ ε from le_of_lt hq, e⟩, rfl⟩))
        fun ⟨q, hq, e⟩ => hz (Or.inl ⟨w, Or.inr ⟨q, show q.1.1 0 ≤ ε from le_of_lt hq, e⟩, rfl⟩)
    · exact absurd (Or.inr ⟨c, rfl⟩) hz
  have key : Class.ofDiffeo (Θ'.trans Q) = Class.ofDiffeo (Θ.trans Q) := by
    refine Class.ofDiffeo_eq_of_collarLines (Θ.trans Q) (Θ'.trans Q) hC ?_
      (fun z hz => congrArg Q (hout z hz)) fun z => ?_
    · rintro w ⟨z, hz, rfl⟩
      obtain ⟨e, he⟩ := hlineC z hz
      rcases e with x | y <;> obtain ⟨t, ht⟩ := hQ _ _ (hΘ _ _ he)
      · exact Or.inl ⟨(t, x), ht.symm⟩
      · exact Or.inr ⟨(t, y), ht.symm⟩
    · by_cases hz : z ∈ C
      · obtain ⟨e, he⟩ := hlineC z hz
        rcases e with x | y <;> obtain ⟨t, ht⟩ := hQ _ _ (hΘ _ _ he) <;>
          obtain ⟨t', ht'⟩ := hQ _ _ (hΘ' _ _ he)
        · exact Or.inr (Or.inl ⟨t, t', x, ht, ht'⟩)
        · exact Or.inr (Or.inr ⟨t, t', y, ht, ht'⟩)
      · exact Or.inl (congrArg Q (hout z hz))
  have e : ∀ v : CollarDiffeo (M := X.as) (N := Y'.as) (f ≫ companion ψ) (companion φ ≫ g),
      Class.ofDiffeo v = Class.vcomp (Class.ofDiffeo (v.trans Q)) (Class.ofDiffeo Q.symm) :=
    fun v => ((Class.vcomp_ofDiffeo _ _).trans (congrArg Class.ofDiffeo
      (CollarDiffeo.ext fun r => Q.symm_apply_apply _))).symm
  rw [e Θ, e Θ', key]

end Oriented.CobBicat
