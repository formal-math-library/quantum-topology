import Canon.FactorizationHomology.SurfacePreimage
import Canon.Lemmas.FactorizationHomology.Particles.Arrows
import Canon.Lemmas.InfinityCat.CatInftyTimes.Product
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopyComponents
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.CoherentNerveInclusion

/-!
# Configurations over the line

A real function on a surface cuts it into parts over the open subsets of the line, and inclusions of
these subsets move the configurations of particles on the parts. If two functions give equivalent
functors to arrows of spaces, for a decay of particles, then there are equivalences between the
configurations on the parts, which commute with these moves and with the decay.

## Main definitions and results

* `FactorizationHomology.ParticleKind.partConfig`: the configurations on the parts.
* `FactorizationHomology.ParticleKind.exists_components`: the equivalences.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve InfinityCat
open InfinityCat.Straightening (arrowOfEdge)

noncomputable section

namespace FactorizationHomology.ParticleKind

variable {s : Bool} (K : ParticleKind s)

/-- The product of the members of a family of spaces, as a simplicial functor. -/
def productOf : EnrichedFunctor SSet.{0} SpaceFamily.{0} CatObj.{0} :=
  (fullInclusion _).comp SSet.{0} CatFamily.product

/-- The product of the configurations on the members of a family, as a simplicial functor. -/
abbrev prod : EnrichedFunctor SSet.{0} (Families s) CatObj.{0} :=
  K.ofFamilies.comp SSet.{0} productOf

/-- The edge of a morphism of families goes to its action on configurations. -/
theorem arrowOfEdge_prod {X Y : Families s} (f : X ⟶ Y) :
    arrowOfEdge (C := CatObj.{0}) ((K.toSpaces ≫ mapOfEnriched productOf).app _
      ((ofNerve (Families s)).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) =
        Arrow.mk ((underlying K.prod).map f) := by
  refine (arrowOfEdge_mapOfEnriched productOf _).trans ?_
  refine (congrArg (underlying productOf).mapArrow.obj
    ((arrowOfEdge_mapOfEnriched K.ofFamilies _).trans
      (congrArg (underlying K.ofFamilies).mapArrow.obj (arrowOfEdge_ofNerve f)))).trans ?_
  exact congrArg Arrow.mk (underlying_comp_map _ _ _).symm

variable {K} {L : ParticleKind s} {ι : Type} [Finite ι] (D : Decay K L ι)

/-- The edge of a decay goes to its action on configurations. -/
theorem arrowOfEdge_decay (X : Families s) :
    arrowOfEdge (C := CatObj.{0}) ((D.toSpaces ≫ mapOfEnriched productOf).app (op ⦋1⦌)
      ((SimplicialNerve (Families s)).σ 0 (objVertex X), stdSimplex.objMk₁ 1)) =
        Arrow.mk ((underlying productOf).map (D.hom X)) := by
  refine (arrowOfEdge_mapOfEnriched productOf _).trans ?_
  exact congrArg (underlying productOf).mapArrow.obj
    ((congrArg arrowOfEdge (transformation_app_edge D.hom D.isNatural_hom _)).trans
      (arrowOfEdge_ofNerve _))

/-- At the end of the interval a decay has the configurations of its products. -/
theorem toSpaces_app_one (y : (SimplicialNerve (Families s)) _⦋1⦌) :
    D.toSpaces.app (op ⦋1⦌) (y, (Δ[1] : SSet.{1}).σ 0 (stdSimplex.obj₀Equiv.symm 1)) =
      L.toSpaces.app (op ⦋1⦌) y := by
  rw [← D.ι₁_toSpaces]
  exact congrArg (D.toSpaces.app (op ⦋1⦌)) (Prod.ext rfl
    (CatTransfer.const_app_one (stdSimplex.obj₀Equiv.symm 1) y).symm)

/-! ### The parts of a surface -/

variable {M : Surface.{0} s} {p p' : C(M, ℝ)}

/-- The part of a surface over an open subset of the line. -/
abbrev part (p : C(M, ℝ)) (U : {U : Set ℝ // IntervalOp.IsDiscLike Set.univ U}) : Surface.{0} s :=
  M.restrict (M.preimageOpens p (fun _ => Set.mem_univ _) U)

/-- The parts of a surface over the members of a family of open subsets of the line. -/
abbrev parts (p : C(M, ℝ)) (X : IntervalOp.Fam.{0} Set.univ) : Families s :=
  M.preimageFam p (fun _ => Set.mem_univ _) X

/-- The inclusions of parts of a surface. -/
abbrev partsHom (p : C(M, ℝ)) {X Y : IntervalOp.Fam.{0} Set.univ} (m : X ⟶ Y) :
    parts p X ⟶ parts p Y :=
  M.preimageHom p (fun _ => Set.mem_univ _) m

/-- The configurations on the parts over the members of a family. -/
abbrev partConfig (K : ParticleKind s) (p : C(M, ℝ)) (X : IntervalOp.Fam.{0} Set.univ) : SSet.{0} :=
  piSSet fun i => K.config (part p (X.down.2 i))

/-- The action of inclusions of parts on configurations. -/
def move (K : ParticleKind s) (p : C(M, ℝ)) {X Y : IntervalOp.Fam.{0} Set.univ} (m : X ⟶ Y) :
    K.partConfig p X ⟶ K.partConfig p Y :=
  (underlying K.prod).map (partsHom p m)

/-- The action of a decay on the configurations on the parts. -/
def partDecay (p : C(M, ℝ)) (X : IntervalOp.Fam.{0} Set.univ) :
    K.partConfig p X ⟶ L.partConfig p X :=
  (underlying productOf).map (D.hom (parts p X))

/-- The action of a decay on the configurations on parts, as a diagram. -/
abbrev partDiagram (p : C(M, ℝ)) : Δ[1] ⊗ (IntervalOp.{0} Set.univ).1 ⟶ CatInfty.{0} :=
  (Δ[1] ◁ (Mfld2Op.preimage M Set.univ p fun _ => Set.mem_univ _).1.1) ≫ (β_ _ _).hom ≫
    D.toSpaces ≫ mapOfEnriched productOf

/-- The edge of an inclusion in the diagram goes to its action on configurations. -/
theorem arrowOfEdge_partDiagram (p : C(M, ℝ)) {X Y : IntervalOp.Fam.{0} Set.univ} (m : X ⟶ Y) :
    arrowOfEdge (C := CatObj.{0}) ((partDiagram D p).app (op ⦋1⦌)
      ((Δ[1] : SSet.{1}).σ 0 (stdSimplex.obj₀Equiv.symm 1), ComposableArrows.mk₁ m)) =
        Arrow.mk ((underlying L.prod).map (partsHom p m)) := by
  have h : (Mfld2Op.preimage M Set.univ p fun _ => Set.mem_univ _).1.1.app (op ⦋1⦌)
      (ComposableArrows.mk₁ m) = (ofNerve (Families s)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (partsHom p m)) :=
    congrArg ((ofNerve _).app _) (mk₁_comp m (Mfld2Op.preimage.functor M p fun _ => Set.mem_univ _))
  refine Eq.trans (congrArg (fun z => arrowOfEdge (C := CatObj.{0})
    ((mapOfEnriched productOf).app (op ⦋1⦌) z))
      ((toSpaces_app_one D _).trans (congrArg (L.toSpaces.app (op ⦋1⦌)) h))) ?_
  exact arrowOfEdge_prod L _

/-- The edge of the interval at an object of the diagram goes to the decay. -/
theorem arrowOfEdge_partDiagram_decay (p : C(M, ℝ)) (X : IntervalOp.Fam.{0} Set.univ) :
    arrowOfEdge (C := CatObj.{0}) ((partDiagram D p).app (op ⦋1⦌)
      (stdSimplex.objMk₁ 1, (IntervalOp.{0} Set.univ).1.σ 0 (nerveEquiv.symm X))) =
        Arrow.mk ((underlying productOf).map (D.hom (parts p X))) := by
  have h : (Mfld2Op.preimage M Set.univ p fun _ => Set.mem_univ _).1.1.app (op ⦋1⦌)
      ((IntervalOp.{0} Set.univ).1.σ 0 (nerveEquiv.symm X)) =
        (SimplicialNerve (Families s)).σ 0 (objVertex (parts p X)) :=
    (SSet.σ_naturality_apply _ 0 _).trans (congrArg ((SimplicialNerve (Families s)).σ 0)
      (vertex_ext rfl))
  refine (congrArg (fun z => arrowOfEdge (C := CatObj.{0}) ((D.toSpaces ≫
    mapOfEnriched productOf).app (op ⦋1⦌) (z, stdSimplex.objMk₁ 1))) h).trans ?_
  exact arrowOfEdge_decay D _

/-- The edge of a morphism at the end of the interval. -/
def inclusionEdge {X Y : IntervalOp.Fam.{0} Set.univ} (m : X ⟶ Y) :
    Edge (X := Δ[1] ⊗ (IntervalOp.{0} Set.univ).1)
      (stdSimplex.obj₀Equiv.symm 1, nerveEquiv.symm X)
      (stdSimplex.obj₀Equiv.symm 1, nerveEquiv.symm Y) :=
  Edge.mk ((Δ[1] : SSet.{1}).σ 0 (stdSimplex.obj₀Equiv.symm 1), ComposableArrows.mk₁ m)
    (Prod.ext (Edge.id (X := Δ[1]) _).src_eq (nerve.edgeMk m).src_eq)
    (Prod.ext (Edge.id (X := Δ[1]) _).tgt_eq (nerve.edgeMk m).tgt_eq)

/-- The edge of the interval at an object. -/
def decayEdge (X : IntervalOp.Fam.{0} Set.univ) :
    Edge (X := Δ[1] ⊗ (IntervalOp.{0} Set.univ).1)
      (stdSimplex.obj₀Equiv.symm 0, nerveEquiv.symm X)
      (stdSimplex.obj₀Equiv.symm 1, nerveEquiv.symm X) :=
  Edge.mk (stdSimplex.objMk₁ 1, (IntervalOp.{0} Set.univ).1.σ 0 (nerveEquiv.symm X))
    (Prod.ext (by ext i; fin_cases i; rfl) (Edge.id (X := (IntervalOp.{0} Set.univ).1) _).src_eq)
    (Prod.ext (by ext i; fin_cases i; rfl) (Edge.id (X := (IntervalOp.{0} Set.univ).1) _).tgt_eq)

/-- **Equivalent functors to arrows of spaces give equivalences between the configurations on the
parts of a surface.** -/
theorem exists_components {F : (Mfld2Op.{0} s).1 ⟶ SpaceArrows}
    (hF : strongMaps.family F = (β_ _ _).hom ≫ D.toSpaces)
    (H : AreNaturallyEquivalentOver SpaceArrows.proj
      ((Mfld2Op.preimage M Set.univ p fun _ => Set.mem_univ _).1.1 ≫ F)
      ((Mfld2Op.preimage M Set.univ p' fun _ => Set.mem_univ _).1.1 ≫ F)) :
    ∃ (η : ∀ X, K.partConfig p X ⟶ K.partConfig p' X)
      (θ : ∀ X, L.partConfig p X ⟶ L.partConfig p' X), (∀ X, IsEquivalence (θ X)) ∧
      (∀ {X Y} (m : X ⟶ Y), AreNaturallyEquivalent (L.move p m ≫ θ Y) (θ X ≫ L.move p' m)) ∧
      ∀ X, AreNaturallyEquivalent (partDecay D p X ≫ θ X) (η X ≫ partDecay D p' X) := by
  obtain ⟨_, h, h₀, h₁, -, hk⟩ := H
  let G : (Δ[1] ⊗ (IntervalOp.{0} Set.univ).1) ⊗ Δ[1] ⟶ CatInfty.{0} :=
    (α_ _ _ _).hom ≫ strongMaps.family h ≫ mapOfEnriched productOf
  have hG₀ : ι₀ ≫ G = partDiagram D p :=
    congrArg (· ≫ mapOfEnriched productOf) ((strongMaps.family_precomp ι₀ h).symm.trans
      ((congrArg strongMaps.family h₀).trans ((strongMaps.family_precomp _ F).trans
        (congrArg (Δ[1] ◁ _ ≫ ·) hF))))
  have hG₁ : ι₁ ≫ G = partDiagram D p' :=
    congrArg (· ≫ mapOfEnriched productOf) ((strongMaps.family_precomp ι₁ h).symm.trans
      ((congrArg strongMaps.family h₁).trans ((strongMaps.family_precomp _ F).trans
        (congrArg (Δ[1] ◁ _ ≫ ·) hF))))
  let c (v : Fin 2) (X : IntervalOp.Fam.{0} Set.univ) := MapEdge.component G rfl rfl
    (stdSimplex.obj₀Equiv.symm v, nerveEquiv.symm X)
  have hc (v X) : IsInvertibleEdge (c v X) := by
    obtain ⟨e, he, he'⟩ := hk (nerveEquiv.symm X)
    refine isInvertibleEdge_of_edge_eq ?_ (he'.map ((fibre _ _).ι ≫
      strongMaps.eval _ _ (stdSimplex.obj₀Equiv.symm v) ≫ 𝟙 _ ≫ mapOfEnriched productOf))
    exact congrArg ((mapOfEnriched productOf).app (op ⦋1⦌)) ((congrArg _ he).trans
      (strongMaps.component_family h _ _).symm)
  have hv₀ (q : C(M, ℝ)) (X) : (partDiagram D q).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0, nerveEquiv.symm X) = objVertex (K.prod.obj (parts q X)) :=
    vertex_ext rfl
  have hv₁ (q : C(M, ℝ)) (X) : (partDiagram D q).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1, nerveEquiv.symm X) = objVertex (L.prod.obj (parts q X)) :=
    vertex_ext rfl
  choose η hη using fun X => Straightening.exists_arrowOfEdge_eq (C := CatObj.{0}) (c 0 X).edge
    ((c 0 X).src_eq.trans (hG₀ ▸ hv₀ p X)) ((c 0 X).tgt_eq.trans (hG₁ ▸ hv₀ p' X))
  choose θ hθ using fun X => Straightening.exists_arrowOfEdge_eq (C := CatObj.{0}) (c 1 X).edge
    ((c 1 X).src_eq.trans (hG₀ ▸ hv₁ p X)) ((c 1 X).tgt_eq.trans (hG₁ ▸ hv₁ p' X))
  refine ⟨η, θ, fun X => CatInfty.isEquivalence_of_arrowOfEdge (hc 1 X) (hθ X),
    fun {X Y} m => ?_, fun X => ?_⟩
  · refine CatInfty.areNaturallyEquivalent_square G (inclusionEdge m) ?_ ?_ (hθ X) (hθ Y)
    · rw [hG₀]
      exact arrowOfEdge_partDiagram D p m
    · rw [hG₁]
      exact arrowOfEdge_partDiagram D p' m
  · refine CatInfty.areNaturallyEquivalent_square G (decayEdge X) ?_ ?_ (hη X) (hθ X)
    · rw [hG₀]
      exact arrowOfEdge_partDiagram_decay D p X
    · rw [hG₁]
      exact arrowOfEdge_partDiagram_decay D p' X

end FactorizationHomology.ParticleKind
