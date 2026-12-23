import Canon.AlgebraicGeometry.IndCoh.DerivedFiberProduct
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.ComplementaryLemmas.SectionsTStructure
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.Affine
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.PointGeometry
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve
import Canon.Lemmas.FurtherNotions.StableExample.FilteredColimits

namespace Given_68f966bb

namespace GivenExample

def target : Prop :=
    ∃ (s : AlgebraicGeometry.HeckeConvolutionData.{0, 0, 0, 0, 0, 0}),
      Nontrivial.{0} (AlgebraicGeometry.HeckeConvolutionData.hecke.{0, 0, 0, 0, 0, 0} s) ∧
      Nontrivial.{0} (AlgebraicGeometry.HeckeConvolutionData.heckeSq.{0, 0, 0, 0, 0, 0} s) ∧
      Nontrivial.{0} (AlgebraicGeometry.HeckeConvolutionData.triple.{0, 0, 0, 0, 0, 0} s)

end GivenExample

namespace HeckeToy

open CategoryTheory

universe u v

/-- A Galois connection between two preorders is an adjunction between the associated categories.
(This is the construction of Mathlib's `GaloisConnection.adjunction`, whose module is not among the
modules that the scaffolding loads.) -/
def gcAdjunction {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] {l : P → Q} {r : Q → P}
    (gc : GaloisConnection l r) : gc.monotone_l.functor ⊣ gc.monotone_u.functor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => homOfLE (gc.le_u (leOfHom f))
          invFun := fun f => homOfLE (gc.l_le (leOfHom f))
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

variable (X : Type)

/-- `Δ : X × X × X → (X × X) × (X × X)`, `(x, y, z) ↦ ((x, y), (y, z))`. -/
def diag : X × X × X → (X × X) × (X × X) := fun w => ((w.1, w.2.1), (w.2.1, w.2.2))

/-- `mult : X × X × X → X × X`, `(x, y, z) ↦ (x, z)`. -/
def mult : X × X × X → X × X := fun w => (w.1, w.2.2)

/-- The external product `(R, S) ↦ R ×ˢ S` of two relations on `X`, as a functor on the product
category. -/
def boxProd : Set (X × X) × Set (X × X) ⥤ Set ((X × X) × (X × X)) where
  obj p := p.1 ×ˢ p.2
  map f := homOfLE (Set.prod_mono (leOfHom f.1) (leOfHom f.2))
  map_id := fun _ => Subsingleton.elim _ _
  map_comp := fun _ _ => Subsingleton.elim _ _

/-- `⊠`: the external product `R ⊠ S := R ×ˢ S`, as a functor in each variable. -/
def boxtimes : Set (X × X) ⥤ Set (X × X) ⥤ Set ((X × X) × (X × X)) :=
  Functor.curry.obj (boxProd X)

/-- `Δ^*`: the inverse image `T ↦ Δ ⁻¹' T` of a subset along `Δ`. -/
def diagPull : Set ((X × X) × (X × X)) ⥤ Set (X × X × X) :=
  (Set.preimage_kernImage (f := diag X)).monotone_l.functor

/-- `Δ_*`: the functor `T ↦ Set.kernImage Δ T = {q | ∀ w, Δ w = q → w ∈ T}`. -/
def diagPush : Set (X × X × X) ⥤ Set ((X × X) × (X × X)) :=
  (Set.preimage_kernImage (f := diag X)).monotone_u.functor

/-- `Δ^*` is left adjoint to `Δ_*`. -/
def diagAdj : diagPull X ⊣ diagPush X :=
  gcAdjunction Set.preimage_kernImage

/-- `mult_*`: the direct image `T ↦ mult '' T` of a subset along `mult`. -/
def multPush : Set (X × X × X) ⥤ Set (X × X) :=
  (Set.image_preimage (f := mult X)).monotone_l.functor

/-- The Hecke convolution data of the toy model attached to the type `X`: relations on `X`, their
external product, and pull-back and push-forward of subsets along `Δ` and `mult`. -/
def relData : AlgebraicGeometry.HeckeConvolutionData.{0, 0, 0, 0, 0, 0} where
  hecke := Set (X × X)
  heckeSq := Set ((X × X) × (X × X))
  triple := Set (X × X × X)
  boxtimes := boxtimes X
  diagPush := diagPush X
  diagPull := diagPull X
  adj := diagAdj X
  multPush := multPush X

/-- The three carrier types of `relData X` are nontrivial as soon as `X` is nonempty. -/
theorem relData_nontrivial [Nonempty X] :
    Nontrivial (relData X).hecke ∧ Nontrivial (relData X).heckeSq ∧
      Nontrivial (relData X).triple :=
  ⟨inferInstanceAs (Nontrivial (Set (X × X))),
    inferInstanceAs (Nontrivial (Set ((X × X) × (X × X)))),
    inferInstanceAs (Nontrivial (Set (X × X × X)))⟩

/-- In the toy model, the convolution `mult_* Δ^* (R ⊠ S)` is the composition of the relations `R`
and `S`. This is a sanity check of the model; `GivenExample.solution` does not use it. -/
theorem convolution_eq (R S : Set (X × X)) :
    (multPush X).obj ((diagPull X).obj (((boxtimes X).obj R).obj S)) =
      {p : X × X | ∃ y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S} :=
  Set.ext fun p =>
    ⟨fun ⟨w, hw, hp⟩ => hp ▸ ⟨w.2.1, hw⟩, fun ⟨y, hy⟩ => ⟨(p.1, y, p.2), hy, rfl⟩⟩

end HeckeToy

/-- The structure has a term whose three carrier types are nontrivial: the toy model on `Bool`. -/
theorem GivenExample.solution : GivenExample.target :=
  ⟨HeckeToy.relData Bool, HeckeToy.relData_nontrivial Bool⟩

/-- (Not from the source text.) The closed term that `GivenExample.solution` above gives for
`HeckeConvolutionData`, written out. -/
noncomputable def example_HeckeConvolutionData :=
  Exists.choose (GivenExample.solution)

end Given_68f966bb

universe w u v

open CategoryTheory Limits Simplicial

namespace AlgebraicGeometry

/-- `Bool → pt`. -/
abbrev bf : Bool ⟶ PUnit.{1} := TypeCat.ofHom fun _ => PUnit.unit

/-- The point `(true, false)` of `Bool ×_pt Bool`. -/
noncomputable abbrev ptTF : pullback bf bf :=
  (Types.pullbackIsoPullback bf bf).inv ⟨(true, false), rfl⟩

/-- The kernel `{(x, y) | x = true}`. -/
abbrev kerFstTrue : Set (pullback bf bf) := {a | pullback.fst bf bf a = true}

/-- The kernel `{(y, z) | z = false}`. -/
abbrev kerSndFalse : Set (pullback bf bf) := {b | pullback.snd bf bf b = false}

/-- `(true, false) ∈ F₁ * F₂` for `F₁ = {x = true}`, `F₂ = {z = false}`: the first factor is pulled
back along `pr₁₂` and the second along `pr₂₃` (in the opposite order no point is reached). -/
theorem convolution_order :
    ptTF ∈ (((ComplementaryLemmas.formalismOfSubsets.convolution bf).obj kerFstTrue).obj kerSndFalse : Set _) := by
  intro t ht
  have e1 : pullback.fst bf bf (SheafFormalism.pr₁₃ bf t) =
      pullback.fst bf bf (pullback.fst (pullback.snd bf bf) (pullback.fst bf bf) t) :=
    ConcreteCategory.congr_hom (pullback.lift_fst (pullback.fst (pullback.snd bf bf)
      (pullback.fst bf bf) ≫ pullback.fst bf bf) (pullback.snd (pullback.snd bf bf)
        (pullback.fst bf bf) ≫ pullback.snd bf bf) _) t
  have e2 : pullback.snd bf bf (SheafFormalism.pr₁₃ bf t) =
      pullback.snd bf bf (pullback.snd (pullback.snd bf bf) (pullback.fst bf bf) t) :=
    ConcreteCategory.congr_hom (pullback.lift_snd (pullback.fst (pullback.snd bf bf)
      (pullback.fst bf bf) ≫ pullback.fst bf bf) (pullback.snd (pullback.snd bf bf)
        (pullback.fst bf bf) ≫ pullback.snd bf bf) _) t
  rw [ht] at e1 e2
  simp only [Types.pullbackIsoPullback_inv_fst_apply, Types.pullbackIsoPullback_inv_snd_apply]
    at e1 e2
  exact And.intro e1.symm e2.symm

/-- The action `F · G = pr₁_*(F ⊗ pr₂^* G)` pushes forward along the first projection:
`true ∈ {x = true} · Bool`. -/
theorem convolutionAction_fst : true ∈ (((ComplementaryLemmas.formalismOfSubsets.convolutionAction bf).obj kerFstTrue).obj
    (Set.univ : Set Bool) : Set Bool) := by
  intro _ ha
  exact And.intro ha (Set.mem_univ _)

namespace DerivedGeometry

/-- The 2-simplex `a ⊆ b ⊆ c` of a cube. -/
noncomputable def cubeCompStruct {X : SSet.{u}} {k : ℕ} (q : SSet.cube.{u} k ⟶ X)
    {a b c : Finset (Fin k)} (hab : a ⊆ b) (hbc : b ⊆ c) :
    SSet.Edge.CompStruct (cubeEdge q hab) (cubeEdge q hbc) (cubeEdge q (hab.trans hbc)) :=
  ((nerve.nonempty_compStruct_iff _ _ _).2 (Subsingleton.elim _ _)).some.map q

/-- The edges of a face of a cube are edges of the cube. -/
lemma cubeEdge_face {X : SSet.{u}} {k m : ℕ}
    (F : ULift.{u} (Finset (Fin k)) ⥤ ULift.{u} (Finset (Fin m))) (q : SSet.cube.{u} m ⟶ X)
    {a b : Finset (Fin k)} (h : a ⊆ b) {a' b' : Finset (Fin m)} (h' : a' ⊆ b')
    (ha : F.obj ⟨a⟩ = ⟨a'⟩) (hb : F.obj ⟨b⟩ = ⟨b'⟩) :
    (cubeEdge (nerveMap F ≫ q) h).edge = (cubeEdge q h').edge := by
  exact congrArg (q.app _) (ComposableArrows.ext₁ ha hb (Subsingleton.elim _ _))

variable {C : Type u} [Category.{v} C] (G : DerivedGeometry C) {X X' Y : C} (f : X ⟶ Y)
  (g : X' ⟶ Y)

/-- A 2-simplex of `DSch` is a commuting triangle of `h DSch`. -/
lemma hoHom_comp {x₀ x₁ x₂ : G.DSch _⦋0⦌} {e₀₁ : G.DSch.Edge x₀ x₁} {e₁₂ : G.DSch.Edge x₁ x₂}
    {e₀₂ : G.DSch.Edge x₀ x₂} (h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    G.hoHom e₀₁ ≫ G.hoHom e₁₂ = G.hoHom e₀₂ :=
  SSet.Truncated.HomotopyCategory.homMk_comp_homMk h.toTruncated

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat in
/-- The scheme that underlies a scheme `X`, regarded as a derived scheme, is `X`. -/
theorem nonempty_trunc_inclObj (X : C) :
    Nonempty (nerveEquiv (G.trunc.app _ (G.inclObj X)) ≅ X) := by
  have h : InfinityCat.AreNaturallyEquivalent (𝟙 (nerve C)) (G.incl ≫ G.trunc) :=
    let ⟨f, h₁, h₂⟩ := G.isIso_unit
    InfinityCat.areNaturallyEquivalent_hom_of_iso ⟨G.adj.unit, f, h₁, h₂⟩
  obtain ⟨F, F', e, h₁, h₂⟩ := InfinityCat.OrdinaryMonads.exists_iso_of_areNaturallyEquivalent h
  let value (φ : nerve C ⟶ nerve C) : C := nerveEquiv (φ.app (Opposite.op ⦋0⦌) (nerveEquiv.symm X))
  exact ⟨eqToIso (congrArg value h₂) ≪≫ (e.app X).symm ≪≫ eqToIso (congrArg value h₁).symm⟩

/-- The diagonal `X ×^L_Y X' → Y` of the chosen square. -/
noncomputable def fiberDiag : G.DSch.Edge (G.derivedFiberProduct f g) (G.inclObj Y) :=
  .mk (cubeEdge (G.fiberSquare (G.inclEdge f) (G.inclEdge g))
    (Finset.empty_subset Finset.univ)).edge (SSet.Edge.src_eq _) (by
      rw [SSet.Edge.tgt_eq, ← SSet.Edge.tgt_eq (cubeEdge (G.fiberSquare (G.inclEdge f)
        (G.inclEdge g)) (Finset.subset_univ {0})), G.fiberSquare_zero, SSet.Edge.tgt_eq])

/-- The square of `X ×^L_Y X'` commutes in the homotopy category: `f ∘ pr₁ = g ∘ pr₂`. -/
theorem derivedFiberProduct_comm :
    G.hoHom (derivedFiberProduct.fst G f g) ≫ G.hoHom (G.inclEdge f) =
      G.hoHom (derivedFiberProduct.snd G f g) ≫ G.hoHom (G.inclEdge g) := by
  rw [G.hoHom_comp ((cubeCompStruct (G.fiberSquare (G.inclEdge f) (G.inclEdge g))
      (Finset.empty_subset {0}) (Finset.subset_univ {0})).ofEq (f₁₂ := G.inclEdge f)
      (f₀₂ := G.fiberDiag f g) rfl (G.fiberSquare_zero _ _) rfl),
    G.hoHom_comp ((cubeCompStruct (G.fiberSquare (G.inclEdge f) (G.inclEdge g))
      (Finset.empty_subset {1}) (Finset.subset_univ {1})).ofEq (f₁₂ := G.inclEdge g)
      (f₀₂ := G.fiberDiag f g) rfl (G.fiberSquare_one _ _) rfl)]

/-- The degenerate case along `𝟙 Y`: the projection `X ×^L_Y Y → Y` is `f ∘ pr₁`. -/
theorem derivedFiberProduct_comm_id :
    G.hoHom (derivedFiberProduct.fst G f (𝟙 Y)) ≫ G.hoHom (G.inclEdge f) =
      G.hoHom (derivedFiberProduct.snd G f (𝟙 Y)) := by
  have h : G.inclEdge (𝟙 Y) = SSet.Edge.id (G.inclObj Y) :=
    (congrArg (fun e ↦ SSet.Edge.map e G.incl) (nerve.edgeMk_id Y)).trans (SSet.Edge.map_id _ _)
  rw [derivedFiberProduct_comm, h]
  simp only [hoHom, SSet.Edge.toTruncated_id]
  exact (congrArg _ (SSet.Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

variable {S : C} (f : X ⟶ S)

/-- `pr₁₃` and `pr₁₂` of `X ×^L_S X ×^L_S X` have the same first factor: `pr₁ ∘ pr₁₃ = pr₁ ∘ pr₁₂`
in the homotopy category (both are the edge `∅ → {1, 2}` of the triple cube). -/
theorem triplePr_one_fst :
    G.hoHom (G.triplePr f 1) ≫ G.hoHom (derivedFiberProduct.fst G f f) =
      G.hoHom (G.triplePr f 2) ≫ G.hoHom (derivedFiberProduct.fst G f f) := by
  have h₁ : (cubeEdge (G.tripleCube (G.inclEdge f)) (a := {1}) (b := {1, 2}) (by decide)).edge =
      (derivedFiberProduct.fst G f f).edge := by
    rw [(cubeEdge_face (upperFace 1) _ (Finset.empty_subset {0}) (a' := {1}) (b' := {1, 2})
      (by decide) (by decide) (by decide)).symm]
    exact congrArg (fun q ↦ (cubeEdge q (Finset.empty_subset ({0} : Finset (Fin 2)))).edge)
      (G.tripleCube_face (G.inclEdge f) 1)
  have h₂ : (cubeEdge (G.tripleCube (G.inclEdge f)) (a := {2}) (b := {1, 2}) (by decide)).edge =
      (derivedFiberProduct.fst G f f).edge := by
    rw [(cubeEdge_face (upperFace 2) _ (Finset.empty_subset {0}) (a' := {2}) (b' := {1, 2})
      (by decide) (by decide) (by decide)).symm]
    exact congrArg (fun q ↦ (cubeEdge q (Finset.empty_subset ({0} : Finset (Fin 2)))).edge)
      (G.tripleCube_face (G.inclEdge f) 2)
  let d : G.DSch.Edge ((G.tripleCube (G.inclEdge f)).app _ (nerveEquiv.symm ⟨∅⟩)) (G.inclObj X) :=
    .mk (cubeEdge (G.tripleCube (G.inclEdge f)) (a := ∅) (b := {1, 2}) (by decide)).edge
      (SSet.Edge.src_eq _) (by
        rw [SSet.Edge.tgt_eq, ← SSet.Edge.tgt_eq (cubeEdge (G.tripleCube (G.inclEdge f))
          (a := {1}) (b := {1, 2}) (by decide)), h₁, SSet.Edge.tgt_eq])
  rw [G.hoHom_comp ((cubeCompStruct (G.tripleCube (G.inclEdge f)) (a := ∅) (b := {1})
      (c := {1, 2}) (by decide) (by decide)).ofEq (f₀₁ := G.triplePr f 1) (f₀₂ := d) rfl h₁ rfl),
    G.hoHom_comp ((cubeCompStruct (G.tripleCube (G.inclEdge f)) (a := ∅) (b := {2})
      (c := {1, 2}) (by decide) (by decide)).ofEq (f₀₁ := G.triplePr f 2) (f₀₂ := d) rfl h₂ rfl)]

/-- `pr₁₃` and `pr₂₃` of `X ×^L_S X ×^L_S X` have the same second factor:
`pr₂ ∘ pr₁₃ = pr₂ ∘ pr₂₃` in the homotopy category (both are the edge `∅ → {0, 1}` of the triple
cube). With `triplePr_one_fst` this pins `pr₁₃` as the outer pair of factors. -/
theorem triplePr_one_snd :
    G.hoHom (G.triplePr f 1) ≫ G.hoHom (derivedFiberProduct.snd G f f) =
      G.hoHom (G.triplePr f 0) ≫ G.hoHom (derivedFiberProduct.snd G f f) := by
  have h₁ : (cubeEdge (G.tripleCube (G.inclEdge f)) (a := {1}) (b := {0, 1}) (by decide)).edge =
      (derivedFiberProduct.snd G f f).edge := by
    rw [(cubeEdge_face (upperFace 1) _ (Finset.empty_subset {1}) (a' := {1}) (b' := {0, 1})
      (by decide) (by decide) (by decide)).symm]
    exact congrArg (fun q ↦ (cubeEdge q (Finset.empty_subset ({1} : Finset (Fin 2)))).edge)
      (G.tripleCube_face (G.inclEdge f) 1)
  have h₀ : (cubeEdge (G.tripleCube (G.inclEdge f)) (a := {0}) (b := {0, 1}) (by decide)).edge =
      (derivedFiberProduct.snd G f f).edge := by
    rw [(cubeEdge_face (upperFace 0) _ (Finset.empty_subset {1}) (a' := {0}) (b' := {0, 1})
      (by decide) (by decide) (by decide)).symm]
    exact congrArg (fun q ↦ (cubeEdge q (Finset.empty_subset ({1} : Finset (Fin 2)))).edge)
      (G.tripleCube_face (G.inclEdge f) 0)
  let d : G.DSch.Edge ((G.tripleCube (G.inclEdge f)).app _ (nerveEquiv.symm ⟨∅⟩)) (G.inclObj X) :=
    .mk (cubeEdge (G.tripleCube (G.inclEdge f)) (a := ∅) (b := {0, 1}) (by decide)).edge
      (SSet.Edge.src_eq _) (by
        rw [SSet.Edge.tgt_eq, ← SSet.Edge.tgt_eq (cubeEdge (G.tripleCube (G.inclEdge f))
          (a := {1}) (b := {0, 1}) (by decide)), h₁, SSet.Edge.tgt_eq])
  rw [G.hoHom_comp ((cubeCompStruct (G.tripleCube (G.inclEdge f)) (a := ∅) (b := {1})
      (c := {0, 1}) (by decide) (by decide)).ofEq (f₀₁ := G.triplePr f 1) (f₀₂ := d) rfl h₁ rfl),
    G.hoHom_comp ((cubeCompStruct (G.tripleCube (G.inclEdge f)) (a := ∅) (b := {0})
      (c := {0, 1}) (by decide) (by decide)).ofEq (f₀₁ := G.triplePr f 0) (f₀₂ := d) rfl h₀ rfl)]

/-- Maps into a convolution `F₁ * F₂` on `X²_S` are maps `pr₁₃^* N ⟶ pr₁₂^* F₁ ⊗ pr₂₃^* F₂`:
`F₁ * F₂` is the pushforward along `pr₁₃` (right adjoint to `pr₁₃^*`) of the tensor product of
`F₁` pulled back along `pr₁₂` and `F₂` along `pr₂₃`. -/
noncomputable def selfIntersectionConvolution_homEquiv
    (F₁ F₂ N : G.qcoh.D (G.hoObj (G.derivedFiberProduct f f))) :
    (N ⟶ ((G.selfIntersectionConvolution f).obj F₁).obj F₂) ≃
      ((G.qcoh.pull (G.hoHom (G.triplePr f 1))).obj N ⟶
        ((G.qcoh.tensor _).obj ((G.qcoh.pull (G.hoHom (G.triplePr f 2))).obj F₁)).obj
          ((G.qcoh.pull (G.hoHom (G.triplePr f 0))).obj F₂)) :=
  ((G.qcoh.adj _).homEquiv _ _).symm

/-- Maps into an action `F · M` on `X` are maps `pr₁^* N ⟶ F ⊗ pr₂^* M`: `F · M` is the
pushforward along the first projection of `X²_S` (right adjoint to `pr₁^*`) of `F ⊗ pr₂^* M`. -/
noncomputable def selfIntersectionAction_homEquiv
    (F₀ : G.qcoh.D (G.hoObj (G.derivedFiberProduct f f)))
    (M N : G.qcoh.D (G.hoObj (G.inclObj X))) :
    (N ⟶ ((G.selfIntersectionAction f).obj F₀).obj M) ≃
      ((G.qcoh.pull (G.hoHom (derivedFiberProduct.fst G f f))).obj N ⟶
        ((G.qcoh.tensor _).obj F₀).obj
          ((G.qcoh.pull (G.hoHom (derivedFiberProduct.snd G f f))).obj M)) :=
  ((G.qcoh.adj _).homEquiv _ _).symm

end DerivedGeometry

/-- `Δ(a, b, c) = ((a, b), (b, c))`. -/
def relDiag (p : Bool × Bool × Bool) : (Bool × Bool) × (Bool × Bool) :=
  ((p.1, p.2.1), (p.2.1, p.2.2))

/-- `mult(a, b, c) = (a, c)`. -/
def relMult (p : Bool × Bool × Bool) : Bool × Bool := (p.1, p.2.2)

/-- `⊠ = ×ˢ` on relations on `Bool`. -/
def prodBifunctor :
    Set (Bool × Bool) ⥤ Set (Bool × Bool) ⥤ Set ((Bool × Bool) × (Bool × Bool)) where
  obj A := Monotone.functor (f := (A ×ˢ ·)) fun _ _ h => Set.prod_mono subset_rfl h
  map h := { app := fun _ => homOfLE (Set.prod_mono h.le subset_rfl) }

/-- The toy Hecke correspondence: relations on `Bool`, `Δ_* = kernImage Δ` with left
adjoint `Δ⁻¹`, `mult_* = mult ''`. -/
abbrev relationHecke : HeckeConvolutionData where
  hecke := Set (Bool × Bool)
  heckeSq := Set ((Bool × Bool) × (Bool × Bool))
  triple := Set (Bool × Bool × Bool)
  boxtimes := prodBifunctor
  diagPush := (Set.preimage_kernImage (f := relDiag)).monotone_u.functor
  diagPull := (Set.preimage_kernImage (f := relDiag)).monotone_l.functor
  adj := (Set.preimage_kernImage (f := relDiag)).adjunction
  multPush := (Set.monotone_image (f := relMult)).functor

/-- `A ⋆ B = mult_*(Δ^*(A ⊠ B))` composes `A` then `B`: `(true, false) ∈ {(true, true)} ⋆
{(true, false)}`. -/
theorem tensor_order : ((true, false) : Bool × Bool) ∈
    ((relationHecke.tensor.obj ({(true, true)} : Set (Bool × Bool))).obj
      ({(true, false)} : Set (Bool × Bool)) : Set (Bool × Bool)) :=
  Exists.intro (true, true, false) (And.intro (And.intro rfl rfl) rfl)

/-- The operation depends only on `(Δ)_*`: any other left adjoint of `(Δ)_*` gives an isomorphic
product. -/
theorem HeckeConvolutionData.tensor_iso_of_adjunction (H : HeckeConvolutionData)
    {L : H.heckeSq ⥤ H.triple} (adj' : L ⊣ H.diagPush) (A B : H.hecke) :
    Nonempty ((H.tensor.obj A).obj B ≅ H.multPush.obj (L.obj ((H.boxtimes.obj A).obj B))) :=
  ⟨H.multPush.mapIso ((H.adj.leftAdjointUniq adj').app _)⟩

end AlgebraicGeometry

/-! ### Sheaves with their tensor product -/

namespace ComplementaryLemmas.Sheaves

universe v₁ u₁

open AlgebraicGeometry MonoidalCategory TensorComplexes

variable {C : Type u} [Category.{v} C] (F : SheafFormalism.{v, u, v₁, u₁} C) {Z W : C}

/-- The structure sheaf is a unit for the tensor product. -/
theorem nonempty_unit_tensor (A : F.D Z) :
    Nonempty (((F.tensor Z).obj (F.unit Z)).obj A ≅ A) :=
  ⟨λ_ A⟩

/-- The tensor product is symmetric. -/
theorem nonempty_tensor_comm (A B : F.D Z) :
    Nonempty (((F.tensor Z).obj A).obj B ≅ ((F.tensor Z).obj B).obj A) :=
  ⟨β_ A B⟩

/-- The tensor product is associative. -/
theorem nonempty_tensor_tensor (A B D : F.D Z) :
    Nonempty (((F.tensor Z).obj (((F.tensor Z).obj A).obj B)).obj D ≅
      ((F.tensor Z).obj A).obj (((F.tensor Z).obj B).obj D)) :=
  ⟨α_ A B D⟩

/-- Pull-back preserves tensor products. -/
theorem nonempty_pull_tensor (f : Z ⟶ W) (A B : F.D W) :
    Nonempty ((F.pull f).obj (((F.tensor W).obj A).obj B) ≅
      ((F.tensor Z).obj ((F.pull f).obj A)).obj ((F.pull f).obj B)) :=
  ⟨(Functor.Monoidal.μIso (F.pull f) A B).symm⟩

/-- Pull-back preserves the structure sheaf. -/
theorem nonempty_pull_unit (f : Z ⟶ W) : Nonempty ((F.pull f).obj (F.unit W) ≅ F.unit Z) :=
  ⟨(Functor.Monoidal.εIso (F.pull f)).symm⟩

section Affine

variable [∀ R : CommRingCat.{u}, HasDerivedCategory.{v} (ModuleCat.{u} R)]

/-- On affine schemes the pull-back of the module `R` along `Spec S ⟶ Spec R` is the module `S`. -/
theorem nonempty_pull_affineFormalism {Z W : CommRingCat.{u}ᵒᵖ} (f : Z ⟶ W) :
    Nonempty ((affineFormalism.pull f).obj ((DerivedCategory.singleFunctor
      (ModuleCat.{u} W.unop) 0).obj (ModuleCat.of W.unop W.unop)) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} Z.unop) 0).obj
          (ModuleCat.of Z.unop Z.unop)) := by
  obtain ⟨e⟩ := nonempty_unit_affineFormalism Z
  obtain ⟨e'⟩ := nonempty_unit_affineFormalism W
  obtain ⟨i⟩ := nonempty_pull_unit affineFormalism f
  exact ⟨(affineFormalism.pull f).mapIso e'.symm ≪≫ i ≪≫ e⟩

end Affine

section Point

attribute [local instance] derivedMonoidal derivedSymmetric

variable (k : Type u) [Field k] [HasDerivedCategory.{u} (ModuleCat.{u} k)]

/-- The convolution on `Spec k` is the tensor product. -/
theorem selfIntersectionConvolution_pointOfField :
    (pointOfField k).selfIntersectionConvolution (𝟙 PUnit.unit) =
      curriedTensor (DerivedCategory (ModuleCat.{u} k)) :=
  rfl

/-- A vector space of infinite dimension is not a coherent complex on `Spec ℚ`. -/
theorem exists_not_isCoh : ∃ (G : DerivedGeometry.{0, 0, 0, 1} PUnit.{1}) (Z : G.Ho)
    (K : G.qcoh.D Z), ¬ G.isCoh Z K := by
  let _ := (DerivedCategory.nonempty_hasDerivedCategory (ModuleCat.{0} ℚ)).some
  let V := ModuleCat.of ℚ (ℕ →₀ ℚ)
  refine ⟨pointOfField ℚ, (pointOfField ℚ).hoObj ((pointOfField ℚ).inclObj PUnit.unit),
    (DerivedCategory.singleFunctor _ 0).obj V, fun h => ?_⟩
  rw [isCoh_pointOfField] at h
  have := h.1 0
  have : IsNoetherian ℚ (ℕ →₀ ℚ) :=
    isNoetherian_of_linearEquiv (DerivedCategory.singleHomologyIso V).toLinearEquiv
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

end Point

end ComplementaryLemmas.Sheaves

/-! ### The convolution on the Hecke stack as a monoidal structure -/

namespace ComplementaryLemmas.HeckeConvolution

open AlgebraicGeometry MonoidalCategory Triangulated

section Properties

variable (H : HeckeConvolutionData.{v, u, v, u, v, u})
  [T : H.TStructureData.{v, u, v, u, v, u, v, u}]

/-- The convolution is associative: `(A ⋆ B) ⋆ C ≅ A ⋆ (B ⋆ C)`. -/
theorem nonempty_tensor_assoc (A B C : H.hecke) :
    Nonempty ((H.tensor.obj ((H.tensor.obj A).obj B)).obj C ≅
      (H.tensor.obj A).obj ((H.tensor.obj B).obj C)) :=
  ⟨T.associatorApp A B C⟩

/-- The convolution of two objects of degrees at most `0` has degrees at most `0`. -/
theorem le_tensor {A B : H.hecke} (hA : T.tHecke.le 0 A) (hB : T.tHecke.le 0 B) :
    T.tHecke.le 0 ((H.tensor.obj A).obj B) :=
  T.isRightTExact_multPush.le_zero _ (T.isRightTExact_diagPull.le_zero _ (T.boxtimes_le hA hB))

/-- The convolution of two objects of degrees at least `0` has degrees at least `0`. -/
theorem ge_tensor {A B : H.hecke} (hA : T.tHecke.ge 0 A) (hB : T.tHecke.ge 0 B) :
    T.tHecke.ge 0 ((H.tensor.obj A).obj B) :=
  T.isLeftTExact_multPush.ge_zero _ (T.isLeftTExact_diagPull.ge_zero _ (T.boxtimes_ge hA hB))

/-- The tensor product of the monoidal category is the convolution `mult_* Δ^* (A ⊠ B)`. -/
theorem heckeMonoidalCategory_tensorObj (A B : H.hecke) :
    (heckeMonoidalCategory H).tensorObj A B =
      H.multPush.obj (H.diagPull.obj ((H.boxtimes.obj A).obj B)) :=
  rfl

end Properties

/-- The associativity isomorphism as a composite: `mult_*` commutes with `⊠ C`, base change, both
ways to multiply out the fourfold product agree, both ways to restrict to it agree, base change,
and `mult_*` commutes with `A ⊠`. -/
theorem associatorApp_hom {H : HeckeConvolutionData.{v, u, v, u, v, u}}
    (T : ThreefoldConvolution.{v, u, v, u, v, u, v, u} H) (A B C : H.hecke) :
    (T.associatorApp A B C).hom =
      (H.diagPull ⋙ H.multPush).map
          ((T.boxtimesMultLeft.hom.app (H.diagPull.obj ((H.boxtimes.obj A).obj B))).app C) ≫
        H.multPush.map (T.baseChangeLeft.hom.app
          ((T.boxtimesLeft.obj (H.diagPull.obj ((H.boxtimes.obj A).obj B))).obj C)) ≫
        T.multPushQuad.hom.app (T.diagPullLeft.obj
          ((T.boxtimesLeft.obj (H.diagPull.obj ((H.boxtimes.obj A).obj B))).obj C)) ≫
        H.multPush.map (T.multPushQuadRight.map (((T.diagPullBoxtimes.hom.app A).app B).app C)) ≫
        H.multPush.map (T.baseChangeRight.inv.app
          ((T.boxtimesRight.obj A).obj (H.diagPull.obj ((H.boxtimes.obj B).obj C)))) ≫
        (H.diagPull ⋙ H.multPush).map
          ((T.boxtimesMultRight.inv.app A).app (H.diagPull.obj ((H.boxtimes.obj B).obj C))) :=
  congrArg (_ ≫ ·) (Category.assoc _ _ _)

section Tensor

variable (M : Type u) [Category.{v} M] [MonoidalCategory M]

/-- The convolution data of the trivial group: the Hecke stack is a point, all maps are identities
and the convolution is the tensor product. -/
abbrev ofMonoidal : HeckeConvolutionData.{v, u, v, u, v, u} where
  hecke := M
  heckeSq := M
  triple := M
  boxtimes := curriedTensor M
  diagPush := 𝟭 M
  diagPull := 𝟭 M
  adj := Adjunction.id
  multPush := 𝟭 M

omit [MonoidalCategory M] in
theorem mate_id : ((mateEquiv (Adjunction.id (C := M)) (Adjunction.id (C := M))).symm
    (.mk _ _ _ _ (𝟙 (𝟭 M ⋙ 𝟭 M)))).natTrans = 𝟙 (𝟭 M ⋙ 𝟭 M) := by
  ext X
  simp [mateEquiv]

omit [MonoidalCategory M] in
theorem isIso_mate_id : IsIso ((mateEquiv (Adjunction.id (C := M)) (Adjunction.id (C := M))).symm
    (.mk _ _ _ _ (𝟙 (𝟭 M ⋙ 𝟭 M)))).natTrans := by
  rw [mate_id]
  infer_instance

/-- The threefold tensor products. -/
noncomputable abbrev threefold :
    ThreefoldConvolution.{v, u, v, u, v, u, v, u} (ofMonoidal M) where
  quadruple := M
  tripleHecke := M
  heckeTriple := M
  boxtimesLeft := curriedTensor M
  boxtimesRight := curriedTensor M
  multPushLeft := 𝟭 M
  multPushRight := 𝟭 M
  boxtimesMultLeft := Iso.refl (curriedTensor M)
  boxtimesMultRight := Iso.refl (curriedTensor M)
  diagPushLeft := 𝟭 M
  diagPushRight := 𝟭 M
  diagPullLeft := 𝟭 M
  diagPullRight := 𝟭 M
  adjLeft := Adjunction.id
  adjRight := Adjunction.id
  diagPullBoxtimes := curriedAssociatorNatIso M
  multPushQuadLeft := 𝟭 M
  multPushQuadRight := 𝟭 M
  multPushQuad := Iso.refl _
  pushLeft := Iso.refl _
  pushRight := Iso.refl _
  isIso_mateLeft := isIso_mate_id M
  isIso_mateRight := isIso_mate_id M

/-- For the trivial group the associativity isomorphism is that of the tensor product. -/
theorem threefold_associatorApp (A B C : M) :
    (threefold M).associatorApp A B C = α_ A B C := by
  have h₁ (X : M) : (threefold M).baseChangeLeft.hom.app X = 𝟙 X := congr_app (mate_id M) X
  have h₂ (X : M) : (threefold M).baseChangeRight.inv.app X = 𝟙 X := by
    have h := (threefold M).baseChangeRight.hom_inv_id_app X
    have h' : (threefold M).baseChangeRight.hom.app X = 𝟙 X := congr_app (mate_id M) X
    erw [h', Category.id_comp] at h
    exact h
  ext
  rw [associatorApp_hom, h₁, h₂]
  simp
  exact Category.comp_id _

variable [Preadditive M] [HasZeroObject M] [HasShift M ℤ]
  [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]

/-- A t-structure for which the tensor product is t-exact in both variables gives t-structures for
the trivial group. -/
noncomputable abbrev tStructureData (t : TStructure M)
    (hle : ∀ A B : M, t.le 0 A → t.le 0 B → t.le 0 (A ⊗ B))
    (hge : ∀ A B : M, t.ge 0 A → t.ge 0 B → t.ge 0 (A ⊗ B)) :
    (ofMonoidal M).TStructureData.{v, u, v, u, v, u, v, u} :=
  { threefold M with
    tHecke := t
    tHeckeSq := t
    tTriple := t
    commShiftDiagPull := inferInstanceAs ((𝟭 M).CommShift ℤ)
    commShiftMultPush := inferInstanceAs ((𝟭 M).CommShift ℤ)
    boxtimes_le := hle _ _
    boxtimes_ge := hge _ _
    isLeftTExact_diagPull := ⟨inferInstanceAs (𝟭 M).IsTriangulated, fun _ h => h⟩
    isRightTExact_diagPull := ⟨inferInstanceAs (𝟭 M).IsTriangulated, fun _ h => h⟩
    isLeftTExact_multPush := ⟨inferInstanceAs (𝟭 M).IsTriangulated, fun _ h => h⟩
    isRightTExact_multPush := ⟨inferInstanceAs (𝟭 M).IsTriangulated, fun _ h => h⟩
    unit := 𝟙_ M
    leftUnitor := leftUnitorNatIso M
    rightUnitor := rightUnitorNatIso M
    triangle := fun A B => by
      change ((threefold M).associatorApp A (𝟙_ M) B).hom ≫ A ◁ (λ_ B).hom = (ρ_ A).hom ▷ B
      rw [threefold_associatorApp]
      exact MonoidalCategory.triangle A B
    pentagon := fun A B C D => by
      change ((threefold M).associatorApp A B C).hom ▷ D ≫
        ((threefold M).associatorApp A (B ⊗ C) D).hom ≫
          A ◁ ((threefold M).associatorApp B C D).hom =
        ((threefold M).associatorApp (A ⊗ B) C D).hom ≫
          ((threefold M).associatorApp A B (C ⊗ D)).hom
      simp only [threefold_associatorApp]
      exact MonoidalCategory.pentagon A B C D }

end Tensor

section Point

variable (k : Type u) [Field k] [HasDerivedCategory.{v} (ModuleCat.{u} k)]

attribute [local instance] TensorComplexes.derivedMonoidal

/-- For the trivial group over a field the sheaves on the Hecke stack are the complexes of vector
spaces, with their usual t-structure, and the convolution is the derived tensor product. -/
noncomputable abbrev trivialGroup :
    (ofMonoidal (DerivedCategory (ModuleCat.{u} k))).TStructureData :=
  tStructureData _ DerivedCategory.TStructure.t
    (fun _ _ hA hB => (TensorComplexes.isLE_tensor (a := 0) (b := 0) ⟨hA⟩ ⟨hB⟩).le)
    (fun _ _ hA hB => (TensorComplexes.isGE_tensor (a := 0) (b := 0) ⟨hA⟩ ⟨hB⟩).ge)

end Point

section Square

/-- The functor `V ↦ V × V` on vector spaces. -/
def double : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ where
  obj V := ModuleCat.of ℚ (V × V)
  map f := ModuleCat.ofHom (f.hom.prodMap f.hom)

/-- Convolution data with the product `A ⋆ B = A × A`, which is not associative. -/
abbrev doubleHecke : HeckeConvolutionData.{0, 1, 0, 1, 0, 1} where
  hecke := ModuleCat.{0} ℚ
  heckeSq := ModuleCat.{0} ℚ
  triple := ModuleCat.{0} ℚ
  boxtimes := double ⋙ Functor.const _
  diagPush := 𝟭 _
  diagPull := 𝟭 _
  adj := Adjunction.id
  multPush := 𝟭 _

/-- The product `A ⋆ B = A × A` comes from no threefold products: `(ℚ ⋆ ℚ) ⋆ ℚ` has dimension `4`
and `ℚ ⋆ (ℚ ⋆ ℚ)` has dimension `2`. -/
theorem isEmpty_threefoldConvolution_double :
    IsEmpty (ThreefoldConvolution.{0, 1, 0, 1, 0, 1, 0, 1} doubleHecke) := by
  refine ⟨fun T => ?_⟩
  let V := ModuleCat.of ℚ ℚ
  have e : ((V × V) × V × V) ≃ₗ[ℚ] V × V := (T.associatorApp V V V).toLinearEquiv
  have h := e.finrank_eq
  simp [V] at h

end Square

end ComplementaryLemmas.HeckeConvolution

namespace ComplementaryLemmas.IndCohStar

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat SSet
  AlgebraicGeometry

variable {P : IndCohStarPresentation.{w, u}} {C D : Set (P.carrier _⦋0⦌)}

variable (P) in
/-- `IndCoh*(S)` has a t-structure: a family of sheaves is connective, or coconnective, when all its
members are. -/
theorem isTStructure_values : P.IsTStructure {F | ∀ i, ((P.push i).app _ F).1 ∈ P.connective}
    {F | ∀ i, ((P.push i).app _ F).1 ∈ P.coconnective} := by
  have := P.quasicategory_index
  have := P.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration P.proj
  exact ⟨isTStructure_sections (M := 𝟙 _) (Category.comp_id _).symm P.isCoCartesianFibration
    P.isTStructure P.exists_directImage, fun i => ⟨fun F hF => hF i, fun F hF => hF i⟩⟩

/-- The t-structure is characterised by the t-exactness of the direct images. -/
theorem eq_values (h : P.IsTStructure C D) :
    C = {F | ∀ i, ((P.push i).app _ F).1 ∈ P.connective} ∧
      D = {F | ∀ i, ((P.push i).app _ F).1 ∈ P.coconnective} :=
  isTStructure_eq_of_subset h.1 (isTStructure_values P).1 (fun F hF i => (h.2 i).1 F hF)
    fun F hF i => (h.2 i).2 F hF

/-- The direct images `IndCoh*(S) ⟶ IndCoh(S₀)` preserve small colimits. -/
theorem preservesSmallColimits_push (i : P.index _⦋0⦌) :
    SSet.PreservesSmallColimits.{w} (P.push i) := by
  have := P.quasicategory_index
  have := P.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration P.proj
  have (s : P.index _⦋0⦌) : Quasicategory (InfinityCat.fibre P.proj s : SSet.{u}) :=
    (P.isTStructure s).isStableCategory.quasicategory
  have := (isTStructure_values P).1.isStableCategory.quasicategory
  refine (preservesSmallColimits_iff _).2 fun K hK h x hx => ?_
  exact (isColimitCocone_coCartesianSections_iff (M := 𝟙 _) P.isCoCartesianFibration
    (Category.comp_id _).symm
    (fun s => hasColimitsOfShape_of_isCocomplete (P.hasSmallColimits s) hK) (fun {s t} f =>
      let ⟨F, hF, hFc, _⟩ := P.exists_directImage f
      ⟨F, hF, (preservesSmallColimits_iff F).1 hFc K hK⟩) P.push
    (fun i => Subcomplex.lift_ι _ _) hx.1).1 hx i

/-- The t-structure on `IndCoh*(S)` is compatible with filtered colimits. -/
theorem isClosedUnderFilteredColimits (h : P.IsTStructure C D) :
    IsClosedUnderFilteredColimits.{w} P.carrier D := by
  rw [(eq_values h).2]
  intro K hK p c hf hc hp i
  obtain ⟨c', ha, -, hc'⟩ := preservesSmallColimits_push i K hK p c hc
  have := P.isClosedUnderFilteredColimits i K hK _ c' hf hc' fun k => hp k i
  rwa [ha] at this

/-- If `S` itself is of finite type, the maps `S → S₀` contract onto the identity of `S`, and
`IndCoh*(S)` is `IndCoh(S)`. -/
theorem isEquivalence_push {i : P.index _⦋0⦌} {c : P.index ⊗ Δ[1] ⟶ P.index}
    (h₀ : ι₀ ≫ c = SSet.const i) (h₁ : ι₁ ≫ c = 𝟙 _)
    (hi : lift (SSet.const i) (𝟙 Δ[1]) ≫ c = SSet.const i) :
    InfinityCat.IsEquivalence (P.push i) :=
  have := P.quasicategory_index
  have : Quasicategory (coCartesianSections P.proj (fst P.index Δ[0]) : SSet.{u}) :=
    (isTStructure_values P).1.isStableCategory.quasicategory
  have := (P.isTStructure i).isStableCategory.quasicategory
  isEquivalence_eval_of_contraction P.isCoCartesianFibration h₀ h₁ hi (Subcomplex.lift_ι _ _)

/-- The presentation of `IndCoh*(S)` for `S = Spec R`, `R` a regular ring of finite type over a field,
by the identity of `S`: ind-coherent sheaves are complexes of modules. -/
noncomputable def ofRing (R : Type u) [Ring R] : IndCohStarPresentation.{u, u + 1} :=
  have h := FurtherNotions.StableExample.isTStructure_derived R
  have := h.isStableCategory.quasicategory
  { index := Δ[0]
    sheaves := derivedInfinityCategory (ModuleCat.{u} R)
    proj := stdSimplex.isTerminalObj₀.from _
    quasicategory_index := ChainColimit.quasicategory_stdSimplex 0
    isCoCartesianFibration := Straightening.isCoCartesianFibration_toPoint _
    hasSmallColimits i := (isEquivalence_pointFibre i).hasSmallColimits_iff.2
      (FurtherTheory.DerivedInfinityCategory.isCocomplete_derivedInfinityCategory _)
    connective := derivedGE (ModuleCat.{u} R) 0
    coconnective := derivedLE (ModuleCat.{u} R) 0
    isTStructure i := isTStructure_pointFibre i h
    isClosedUnderFilteredColimits i := isClosedUnderFilteredColimits_pointFibre i
      (FurtherNotions.StableExample.isClosedUnderFilteredColimits_derivedLE R 0)
    exists_directImage f := exists_transport_point f }

/-- For `S = Spec R` the direct image identifies `IndCoh*(S)` with the complexes of `R`-modules. -/
theorem isEquivalence_push_ofRing (R : Type u) [Ring R] (i : (ofRing R).index _⦋0⦌) :
    InfinityCat.IsEquivalence ((ofRing R).push i) :=
  isEquivalence_push (c := stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- For `S = Spec R`, `R` not zero, not every object of `IndCoh*(S)` is coconnective. -/
theorem not_isTStructure_univ (R : Type u) [Ring R] [Nontrivial R]
    (C : Set ((ofRing R).carrier _⦋0⦌)) : ¬ (ofRing R).IsTStructure C Set.univ := by
  intro h
  have ht := FurtherNotions.StableExample.isTStructure_derived R
  have : Quasicategory (ofRing R).sheaves := ht.isStableCategory.quasicategory
  obtain ⟨x, q, hq⟩ := DerivedHo.exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) (-1)).obj (ModuleCat.of R R))
  let i : (ofRing R).index _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨-, -, G, -, hG⟩ := (isEquivalence_push_ofRing R i).comp (isEquivalence_pointFibre i)
  have hx : x ∈ derivedLE (ModuleCat.{u} R) 0 :=
    ht.coconnective_of_iso (nonempty_hoObj_iso_of_areNaturallyEquivalent hG x)
      ((h.2 i).2 (G.app _ x) trivial)
  have h₁ := ((CochainComplex.isGE_iff _ _).1 ((mem_derivedLE_iff x 0 0 neg_zero).1 hx) (-1)
    (by omega)).isZero_homology
  have h₂ := h₁.of_iso (asIso (HomologicalComplex.homologyMap q (-1)) ≪≫ Iso.refl _)
  have h₃ := h₂.of_iso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-1)
    (ModuleCat.of R R)).symm
  exact not_subsingleton R (ModuleCat.isZero_iff_subsingleton.1 h₃)

end ComplementaryLemmas.IndCohStar
