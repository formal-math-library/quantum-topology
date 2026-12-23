/-
The singular manifolds with an open embedding in a given one, ordered by images.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.EmbeddingCover
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.Topology.Conical.FamilyFactor
import Canon.Lemmas.Topology.Conical.OpenSubspace
import Canon.Lemmas.Topology.Conical.ParacompactOpens
import Canon.Lemmas.Topology.Conical.Splitting.Pieces

/-!
# Models over a singular manifold

A model over a singular manifold `M` is a singular manifold with an open embedding in `M`.  Models
are ordered by their images; a smaller model has a unique embedding in a larger one over `M`, so
they form a diagram of singular manifolds with `M` at the top, along which embeddings are
cancelled.  Open subspaces are models.

## Main definitions

* `Topology.Model M`, `Topology.Model.image`, `Topology.Model.diagram`.
* `Topology.Model.ofOpens`: an open subset as a model.
-/

open CategoryTheory Simplicial Opposite Set Topology TopologicalSpace

noncomputable section

namespace Topology

/-- The vertices of spaces of parameters of simplices of dimension zero. -/
instance : Subsingleton (Fin (op ⦋0⦌).unop.len → ℝ) := inferInstanceAs (Subsingleton (Fin 0 → ℝ))

/-- A singular manifold with an open embedding in `M`. -/
structure Model (M : SnglrInfty) : Type 1 where
  /-- The manifold. -/
  src : SnglrInfty
  /-- The embedding. -/
  hom : src ⟶ M

namespace Model

variable {M : SnglrInfty}

/-- The embedding on points. -/
def toFun (a : Model M) (x : a.src.space.carrier) : M.space.carrier :=
  a.hom.1 (0, x)

theorem isOpenEmbedding_toFun (a : Model M) : IsOpenEmbedding a.toFun :=
  a.hom.2.isOpenEmbedding 0

theorem hom_apply (a : Model M) (z) : a.hom.1 z = a.toFun z.2 :=
  congrArg (fun t => a.hom.1 (t, z.2)) (Subsingleton.elim z.1 0)

/-- The image of a model. -/
def image (a : Model M) : Opens M.space.carrier :=
  ⟨range a.toFun, a.isOpenEmbedding_toFun.isOpen_range⟩

theorem mem_image {a : Model M} {p : M.space.carrier} : p ∈ a.image ↔ ∃ x, a.toFun x = p :=
  Iff.rfl

instance : Preorder (Model M) := Preorder.lift image

theorem le_def {a b : Model M} : a ≤ b ↔ a.image ≤ b.image :=
  Iff.rfl

/-- The embedding of a model cancels. -/
theorem hom_cancel (b : Model M) {A : SnglrInfty} {u v : A ⟶ b.src} (h : u ≫ b.hom = v ≫ b.hom) :
    u = v := by
  refine Subtype.ext (funext fun z => ?_)
  have h' : b.hom.1 (z.1, u.1 z) = b.hom.1 (z.1, v.1 z) := congrArg (fun w => w.1 z) h
  exact congrArg Prod.snd (b.hom.2.1.injective (a₁ := (z.1, u.1 z)) (a₂ := (z.1, v.1 z))
    (Prod.ext rfl h'))

/-- A smaller model embeds in a larger one over `M`. -/
theorem exists_lift {a b : Model M} (h : a ≤ b) : ∃ u : a.src ⟶ b.src, u ≫ b.hom = a.hom := by
  choose k hk using fun z : (Fin (op ⦋0⦌).unop.len → ℝ) × a.src.space.carrier =>
    h (⟨z.2, (a.hom_apply z).symm⟩ : a.hom.1 z ∈ a.image)
  have hk' : ∀ z, b.hom.1 (z.1, k z) = a.hom.1 z := fun z => (b.hom_apply _).trans (hk z)
  exact ⟨⟨k, b.hom.2.of_comp a.hom.2 hk'⟩, Subtype.ext (funext hk')⟩

/-- The embedding of a smaller model in a larger one. -/
def lift {a b : Model M} (h : a ≤ b) : a.src ⟶ b.src :=
  (exists_lift h).choose

theorem lift_hom {a b : Model M} (h : a ≤ b) : lift h ≫ b.hom = a.hom :=
  (exists_lift h).choose_spec

theorem eq_lift {a b : Model M} (h : a ≤ b) {u : a.src ⟶ b.src} (hu : u ≫ b.hom = a.hom) :
    u = lift h :=
  b.hom_cancel (hu.trans (lift_hom h).symm)

variable (M) in
/-- The models as a diagram of singular manifolds. -/
def diagram : Model M ⥤ SnglrInfty where
  obj a := a.src
  map h := lift (leOfHom h)
  map_id a := (eq_lift le_rfl (Category.id_comp a.hom)).symm
  map_comp {a b c} h h' := (eq_lift ((leOfHom h).trans (leOfHom h'))
    (by rw [Category.assoc, lift_hom, lift_hom])).symm

variable (M) in
/-- The manifold as a model over itself. -/
def self : Model M :=
  ⟨M, 𝟙 M⟩

theorem le_self (a : Model M) : a ≤ self M :=
  fun p _ => ⟨p, rfl⟩

theorem image_self : (self M).image = ⊤ :=
  top_le_iff.1 fun p _ => ⟨p, rfl⟩

/-- The diagram sends a model to the top by its embedding. -/
theorem diagram_map_self {a : Model M} (h : a ⟶ self M) : (diagram M).map h = a.hom :=
  (eq_lift (leOfHom h) (Category.comp_id a.hom)).symm

/-- Composition with the embedding of a smaller model in a larger one is injective on simplices
of embeddings. -/
theorem sComp_lift_injective {a b : Model M} (h : a ≤ b) (A : SnglrInfty)
    (L : SimplexCategoryᵒᵖ) : Function.Injective
      fun φ : (SimplicialCategory.sHom A a.src).obj L =>
        CoherentNerve.sComp φ (CoherentNerve.constSimplex (lift h) L) := by
  intro φ ψ e
  refine Subtype.ext (funext fun z => ?_)
  have hz := congrArg (fun w => (w : (embeddingSpace A.space b.src.space).obj L).1 z) e
  exact congrArg Prod.snd ((lift h).2.1.injective (a₁ := (0, φ.1 z)) (a₂ := (0, ψ.1 z))
    (Prod.ext rfl ((congrArg (fun t => (lift h).1 (t, φ.1 z)) (Subsingleton.elim _ _)).trans
      (hz.trans (congrArg (fun t => (lift h).1 (t, ψ.1 z)) (Subsingleton.elim _ _))))))

/-- An open subset as a model. -/
def ofOpens (V : Opens M.space.carrier) : Model M :=
  have := M.space.paracompactSpace_opens V
  ⟨M.space.openSubspace V.isOpen,
    ⟨_, M.space.isOpenEmbeddingFamily_val V.isOpen _⟩⟩

theorem image_ofOpens (V : Opens M.space.carrier) : (ofOpens V).image = V :=
  Opens.ext Subtype.range_val

theorem ofOpens_le {V : Opens M.space.carrier} {a : Model M} :
    ofOpens V ≤ a ↔ V ≤ a.image := by
  rw [le_def, image_ofOpens]

theorem ofOpens_injective : Function.Injective (ofOpens (M := M)) :=
  Function.LeftInverse.injective (g := image) image_ofOpens

end Model

end Topology

end
