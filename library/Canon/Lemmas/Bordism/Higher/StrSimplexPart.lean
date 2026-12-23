import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.Submanifold

/-!
# The part of a family of structured bordisms with labels in an open and closed set

For an open and closed subset `U` of `X`, the points of a family of bordisms with an
`(X, E)`-structure whose labels lie in `U` form a family of bordisms.

## Main results

* `HigherBord.StrSimplex.labelPart`: the part with labels in `U`.
* `HigherBord.StrSimplex.exists_labelPart`: this part with the structure of the family.
-/

open Bundle

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {r n d l : ℕ} {k : Fin d → ℕ}

namespace StrSimplex

variable (σ : StrSimplex F E r n d k l) {U : Set X}

/-- The points with label in an open set are near each of them all the points of the family. -/
theorem exists_isOpen_labels (hU : IsOpen U) {x : Total r d l} (hx : x ∈ σ.M)
    (hxU : σ.base ⟨x, hx⟩ ∈ U) : ∃ W : Set (Ambient r d l), IsOpen W ∧ x.toAmbient ∈ W ∧
      Total.toAmbient '' σ.M ∩ W =
        Total.toAmbient '' {y | ∃ h : y ∈ σ.M, σ.base ⟨y, h⟩ ∈ U} ∩ W := by
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (hU.preimage σ.continuous_base)
  obtain ⟨W, hW, rfl⟩ := Total.isInducing_toAmbient.isOpen_iff.1 hO
  have key : ∀ y (hy : y ∈ σ.M), Total.toAmbient y ∈ W ↔ σ.base ⟨y, hy⟩ ∈ U := fun y hy =>
    Set.ext_iff.1 hOU ⟨y, hy⟩
  refine ⟨W, hW, (key x hx).2 hxU, Set.ext fun e => ?_⟩
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
    exact ⟨⟨y, ⟨hy, (key y hy).1 hyW⟩, rfl⟩, hyW⟩
  · rintro ⟨⟨y, ⟨hy, -⟩, rfl⟩, hyW⟩
    exact ⟨⟨y, hy, rfl⟩, hyW⟩

/-- The family of the points of a family of structured bordisms whose labels lie in an open and
closed set. -/
def labelPart (hU : IsClopen U) : PBordSimplex r n d k l where
  I := σ.I
  M := {x | ∃ h : x ∈ σ.M, σ.base ⟨x, h⟩ ∈ U}
  subset_box x hx := σ.subset_box x hx.1
  isBounded := σ.isBounded.subset (Set.image_mono fun _ hx => hx.1)
  isClosed x hx hbox := by
    obtain ⟨C, hC, hCU⟩ := isClosed_induced_iff.1 (hU.1.preimage σ.continuous_base)
    have h1 : x ∈ σ.M := σ.isClosed x (closure_mono (fun _ h => h.1) hx) hbox
    refine ⟨h1, (Set.ext_iff.1 hCU ⟨x, h1⟩).1 ?_⟩
    exact closure_minimal (fun y hy => (Set.ext_iff.1 hCU ⟨y, hy.1⟩).2 hy.2) hC hx
  proper K hK hKc := by
    obtain ⟨C, hC, hCU⟩ := isClosed_induced_iff.1 (hU.1.preimage σ.continuous_base)
    have he : {x | ∃ h : x ∈ σ.M, σ.base ⟨x, h⟩ ∈ U} ∩ Prod.snd ⁻¹' K =
        σ.M ∩ Prod.snd ⁻¹' K ∩ C := Set.ext fun y =>
      ⟨fun h => ⟨⟨h.1.1, h.2⟩, (Set.ext_iff.1 hCU ⟨y, h.1.1⟩).2 h.1.2⟩,
        fun h => ⟨⟨h.1.1, (Set.ext_iff.1 hCU ⟨y, h.1.1⟩).1 h.2⟩, h.1.2⟩⟩
    rw [he]
    exact (σ.proper K hK hKc).inter_right hC
  submersion x hx := by
    obtain ⟨W, hW, hxW, he⟩ := σ.exists_isOpen_labels hU.2 hx.1 hx.2
    exact (σ.submersion x hx.1).congr_inter hW hxW he
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨W, hW, hxW, he⟩ := σ.exists_isOpen_labels hU.2 hx.1 hx.2
    exact (σ.cut_submersive i j x hx.1 h1 h2).congr_inter hW hxW he

/-- The part of a family of structured bordisms with labels in an open and closed set, with the
structure of the family. -/
theorem exists_labelPart (hU : IsClopen U) :
    ∃ τ : StrSimplex F E r n d k l,
      τ.I = σ.I ∧ τ.graphInf = σ.graphInf ∩ {z | z.2.proj ∈ U} := by
  let P := σ.labelPart hU
  have hv : ∀ x, x ∈ P.M → verticalSpace P.M x = verticalSpace σ.M x := fun x hx => by
    obtain ⟨W, hW, hxW, he⟩ := σ.exists_isOpen_labels hU.2 hx.1 hx.2
    exact verticalSpace_congr_inter hW hxW he.symm
  refine ⟨StrSimplex.ofContinuous P (fun x => σ.base ⟨x.1, x.2.1⟩)
    (σ.continuous_base.comp (Continuous.subtype_mk continuous_subtype_val _))
    (fun x => (LinearEquiv.ofEq _ _ (hv x.1 x.2)).trans (σ.triv ⟨x.1, x.2.1⟩)) ?_, rfl,
    Set.ext fun z => ⟨?_, ?_⟩⟩
  · let φ : verticalBundle P.M → verticalBundle σ.M := fun p =>
      ⟨p.1, p.2.1.1, (hv _ p.2.1) ▸ p.2.2⟩
    have hφ : Continuous φ := Continuous.subtype_mk continuous_subtype_val _
    exact σ.continuous_triv.comp hφ
  · rintro ⟨q, rfl⟩
    exact ⟨⟨⟨q.1, q.2.1.1, (hv _ q.2.1) ▸ q.2.2⟩, rfl⟩, q.2.1.2⟩
  · rintro ⟨⟨q, rfl⟩, hqU⟩
    exact ⟨⟨q.1, ⟨q.2.1, hqU⟩, (hv _ ⟨q.2.1, hqU⟩).symm ▸ q.2.2⟩, rfl⟩

end StrSimplex

end HigherBord
