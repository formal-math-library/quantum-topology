import Canon.Geometry.Manifold.Bordism.Local.GeometricStructure.Isotopy
import Canon.Lemmas.ComplementaryLemmas.Isotopy.ConstantMaps

/-!
# Geometric structures with isotopies whose values are sets

A family of sets on which the points of the smooth sets of morphisms act, independently of the
parameter, is a geometric structure with isotopies. It sees objectwise weak equivalences as
isomorphisms.
-/

open CategoryTheory Opposite Simplicial DiscretePresheaf StructuredManifoldSite
open StructuredManifoldSite.GeometricStructureBar

noncomputable section

namespace ComplementaryLemmas

variable {S : StructuredManifoldSite} {d : ℕ} {j : S.CartesianEmbedding}

/-- The action of a point over the one-point cartesian space, seen as a constant family. -/
def constantAction (E : GeometricStructureBar S d j) {X Y : S.FEmb d}
    (φ : FEmb.BarPoint X Y (j.obj (ExtendedSimplex.cartesianSpace 0))) : E.obj Y ⟶ E.obj X where
  app L := E.act (φ.restrict (j.map (toOrigin L.unop)))
  naturality L L' a := by
    have h := E.act_restrict a.unop (φ.restrict (j.map (toOrigin L.unop)))
    rw [← FEmb.BarPoint.restrict_restrict, ← j.map_comp] at h
    exact h

/-- Maps of geometric structures respect the constant actions. -/
theorem constantAction_comp {E E' : GeometricStructureBar S d j} (f : E ⟶ E') {X Y : S.FEmb d}
    (φ : FEmb.BarPoint X Y (j.obj (ExtendedSimplex.cartesianSpace 0))) :
    constantAction E φ ≫ f.app X = f.app Y ≫ constantAction E' φ :=
  NatTrans.ext <| funext fun _ => f.comm _

variable (d j) in
/-- Sets on which the points of the smooth sets of morphisms act, independently of the parameter. -/
structure PointAction where
  /-- The set of a family. -/
  obj : S.FEmb d → Type
  /-- The action of a point. -/
  act {X Y : S.FEmb d} {L : CartesianSpace} : FEmb.BarPoint X Y (j.obj L) → obj Y → obj X
  act_restrict {X Y : S.FEmb d} {L L' : CartesianSpace} (a : L' ⟶ L)
    (φ : FEmb.BarPoint X Y (j.obj L)) (t : obj Y) : act (φ.restrict (j.map a)) t = act φ t
  act_id (X : S.FEmb d) (L : CartesianSpace) (t : obj X) :
    act (FEmb.BarPoint.id X (j.obj L)) t = t
  act_comp {X Y Z : S.FEmb d} {L : CartesianSpace} (φ : FEmb.BarPoint X Y (j.obj L))
    (ψ : FEmb.BarPoint Y Z (j.obj L)) (t : obj Z) : act (φ.comp ψ) t = act φ (act ψ t)

variable (T : PointAction d j)

/-- The geometric structure given by sets on which the points act. -/
def PointAction.toStructure : GeometricStructureBar S d j where
  obj X := constantSmooth (T.obj X)
  act φ := (Functor.const SimplexCategoryᵒᵖ).map (↾T.act φ)
  act_restrict a φ := by
    ext n t
    exact T.act_restrict a φ t
  act_id X L := by
    ext n t
    exact T.act_id X L t
  act_comp φ ψ := by
    ext n t
    exact T.act_comp φ ψ t

/-- A geometric structure given by sets sees objectwise weak equivalences as isomorphisms. -/
theorem PointAction.isLocal_toStructure :
    (objectwiseWeakEquivalences S d j).isLocal T.toStructure := by
  intro A B q hq
  refine ⟨fun h h' e => hom_ext fun X => ?_, fun g => ?_⟩
  · exact (bijective_comp_constantSmooth (hq X) (T.obj X)).1
      (congrArg (fun f : A ⟶ T.toStructure => f.app X) e)
  · let Z := T.toStructure
    have ext (X : S.FEmb d) : ∃ h : B.obj X ⟶ Z.obj X, q.app X ≫ h = g.app X :=
      (bijective_comp_constantSmooth (hq X) (T.obj X)).2 (g.app X)
    choose h hh using ext
    have hc {X Y : S.FEmb d} (φ : FEmb.BarPoint X Y (j.obj (ExtendedSimplex.cartesianSpace 0))) :
        constantAction B φ ≫ h X = h Y ≫ constantAction Z φ :=
      (bijective_comp_constantSmooth (hq Y) (T.obj X)).1 (by
        change q.app Y ≫ constantAction B φ ≫ h X = q.app Y ≫ h Y ≫ constantAction Z φ
        rw [← Category.assoc, ← constantAction_comp, Category.assoc, hh, constantAction_comp,
          ← Category.assoc, hh])
    refine ⟨⟨h, fun {X Y L} φ => ?_⟩, hom_ext hh⟩
    ext n b
    let p := pointOf L
    let b₀ := ((B.obj Y).map p.op).app n b
    have e₀ : (φ.restrict (j.map p)).restrict (j.map (toOrigin _)) =
        φ.restrict (j.map p) := by
      rw [← eq_toOrigin (𝟙 _), j.map_id, FEmb.BarPoint.restrict_id]
    have e₁ := congrArg (fun f => (f.app (op (ExtendedSimplex.cartesianSpace 0))).app n b₀)
      (hc (φ.restrict (j.map p)))
    change ((h X).app _).app n ((B.act (FEmb.BarPoint.restrict _ _)).app n b₀) =
      T.act (FEmb.BarPoint.restrict _ _) (((h Y).app _).app n b₀) at e₁
    rw [e₀] at e₁
    have e₂ (W : S.FEmb d) (x : ((B.obj W).obj (op L)).obj n) :
        ((h W).app _).app n (((B.obj W).map p.op).app n x) = ((h W).app (op L)).app n x :=
      congrArg (fun f : (B.obj W).obj (op L) ⟶ disc (T.obj W) => f.app n x) ((h W).naturality p.op)
    have e₃ := congrArg (fun f => f.app n b) (B.act_restrict p φ)
    change (B.act (φ.restrict (j.map p))).app n b₀ =
      ((B.obj X).map p.op).app n ((B.act φ).app n b) at e₃
    exact (e₂ X _).symm.trans ((congrArg (((h X).app _).app n) e₃.symm).trans
      (e₁.trans ((T.act_restrict p φ _).trans (congrArg (T.act φ) (e₂ Y b)))))

end ComplementaryLemmas
