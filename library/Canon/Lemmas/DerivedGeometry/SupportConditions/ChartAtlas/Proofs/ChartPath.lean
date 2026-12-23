import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RelatedClasses
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartModel
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# The path of a chart

Two composites of edges of dg points with the same source and target, whose composites with an
arrow that is strongly initial along a map of the points agree, are homotopic.  So the composite
maps of their algebras are the ends of a path.  For a chart the target is the resolution of the
level, and the path ends in the exterior algebra on the generators of the conormal module.

## Main results

* `DerivedGeometry.Prestack.exists_path_of_isStronglyInitial`: the path.
* `DerivedGeometry.Prestack.exists_edge_of_isStronglyInitial`: edges with given composites.
* `DerivedGeometry.SupportConditions.exists_chartPath`: the path of a chart.
* `DerivedGeometry.SupportConditions.exists_chartEdge_path`: the edge to a chart and its path.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Edges with the simplices of maps of algebras compose to an edge with that of the composite. -/
theorem exists_compStruct_algebraEdge_comp {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {f : R.1 ⟶ S.1} {g : S.1 ⟶ T.1} {a b c : (DGAlgebra k) _⦋0⦌} (u : Edge a b) (v : Edge b c)
    (hu : u.edge = (algebraEdge f).edge) (hv : v.edge = (algebraEdge g).edge) :
    ∃ w : Edge a c, w.edge = (algebraEdge (f ≫ g)).edge ∧ Nonempty (Edge.CompStruct u v w) := by
  obtain ⟨c₀⟩ := (nerve.nonempty_compStruct_iff (algebraMapHom f) (algebraMapHom g)
    (algebraMapHom (f ≫ g))).2 (homOfMap_comp f g).symm
  have s : Edge.CompStruct (algebraEdge f) (algebraEdge g) (algebraEdge (f ≫ g)) :=
    c₀.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
  obtain rfl : a = algebraVertex R :=
    u.src_eq.symm.trans ((congrArg _ hu).trans (algebraEdge f).src_eq)
  obtain rfl : c = algebraVertex T :=
    v.tgt_eq.symm.trans ((congrArg _ hv).trans (algebraEdge g).tgt_eq)
  obtain rfl : b = algebraVertex S :=
    v.src_eq.symm.trans ((congrArg _ hv).trans (algebraEdge g).src_eq)
  obtain rfl := Edge.ext hu
  obtain rfl := Edge.ext hv
  exact ⟨_, rfl, ⟨s⟩⟩

/-- Maps of algebras with edges of one class are the ends of a path. -/
theorem exists_path_of_homMk_eq {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {f h : R.1 ⟶ S.1} {a b : (DGAlgebra k) _⦋0⦌} (u v : Edge a b)
    (hu : u.edge = (algebraEdge f).edge) (hv : v.edge = (algebraEdge h).edge)
    (huv : homMk (V := (truncation 2).obj (DGAlgebra k)) u.toTruncated = homMk v.toTruncated) :
    ∃ H : R.1 ⟶ PathForms.obj S.1,
      H ≫ PathForms.eval S.1 0 = f ∧ H ≫ PathForms.eval S.1 1 = h := by
  have := quasicategory_dgAlgebra k
  obtain rfl : a = algebraVertex R :=
    u.src_eq.symm.trans ((congrArg _ hu).trans (algebraEdge f).src_eq)
  obtain rfl : b = algebraVertex S :=
    u.tgt_eq.symm.trans ((congrArg _ hu).trans (algebraEdge f).tgt_eq)
  obtain rfl := Edge.ext hu
  obtain rfl := Edge.ext hv
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (algebraEdge f) (algebraEdge (𝟙 S.1))
    (algebraEdge h)).2 (by
      rw [Edge.ext (algebraEdge_id_edge_eq S)]
      exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
        (Category.comp_id _)).trans huv)
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_compStruct c
  exact ⟨H, h₀.trans (Category.comp_id _), h₁⟩

namespace Prestack

variable {Y : Prestack k} (hT : InfinityCat.IsEquivalence (toAnimated k))
include hT

/-- **The path of two composites.**  When the composites of two pairs of edges of dg points with
a strongly initial arrow agree, the composites of their algebra maps are the ends of a path. -/
theorem exists_path_of_isStronglyInitial {Q : SSet.{u + 1}} [Quasicategory Q] {G : Y.points ⟶ Q}
    {w : Q _⦋0⦌} {d z z' y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {b : Edge w (G.app _ ((dgPoints.point Y).app _ d))}
    (hb : IsStronglyInitial (underObjects.ofEdge (G := G) b))
    {R A A' S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ A.1} {ψ : A.1 ⟶ S.1}
    {φ' : R.1 ⟶ A'.1} {ψ' : A'.1 ⟶ S.1}
    (a₁ : Edge d z) (a₂ : Edge z y) (b₁ : Edge d z') (b₂ : Edge z' y)
    (ha₁ : (dgPoints.algebra Y).app _ a₁.edge = (algebraEdge φ).edge)
    (ha₂ : (dgPoints.algebra Y).app _ a₂.edge = (algebraEdge ψ).edge)
    (hb₁ : (dgPoints.algebra Y).app _ b₁.edge = (algebraEdge φ').edge)
    (hb₂ : (dgPoints.algebra Y).app _ b₂.edge = (algebraEdge ψ').edge)
    (heq : homMk (V := (truncation 2).obj Q) b.toTruncated ≫
        homMk (V := (truncation 2).obj Q) ((a₁.map (dgPoints.point Y)).map G).toTruncated ≫
          homMk (V := (truncation 2).obj Q) ((a₂.map (dgPoints.point Y)).map G).toTruncated =
      homMk (V := (truncation 2).obj Q) b.toTruncated ≫
        homMk (V := (truncation 2).obj Q) ((b₁.map (dgPoints.point Y)).map G).toTruncated ≫
          homMk (V := (truncation 2).obj Q) ((b₂.map (dgPoints.point Y)).map G).toTruncated)
    {T : CommDGAlgCat.{u} k} (p : S.1 ⟶ T) :
    ∃ H : R.1 ⟶ PathForms.obj T,
      H ≫ PathForms.eval T 0 = φ ≫ ψ ≫ p ∧ H ≫ PathForms.eval T 1 = φ' ≫ ψ' ≫ p := by
  obtain ⟨hdq, hYq, -⟩ := id (isEquivalence_dgPoints_fst hT Y)
  have := quasicategory_dgAlgebra k
  have := isEquivalence_hoFunctor_map (isEquivalence_dgPoints_fst hT Y)
  let P := (hoFunctor.map (dgPoints.point Y)).toFunctor
  -- the composites in the points
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (dgPoints Y : SSet.{u + 1})) a₁.toTruncated ≫
      homMk a₂.toTruncated)
  obtain ⟨b', hb'⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (dgPoints Y : SSet.{u + 1})) b₁.toTruncated ≫
      homMk b₂.toTruncated)
  have hmap : ∀ {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (c₁ : Edge d x) (c₂ : Edge x y)
      (c : Edge d y), homMk (V := (truncation 2).obj (dgPoints Y : SSet.{u + 1})) c.toTruncated =
        homMk c₁.toTruncated ≫ homMk c₂.toTruncated →
      homMk (V := (truncation 2).obj Q) ((c.map (dgPoints.point Y)).map G).toTruncated =
        homMk (V := (truncation 2).obj Q) ((c₁.map (dgPoints.point Y)).map G).toTruncated ≫
          homMk (V := (truncation 2).obj Q) ((c₂.map (dgPoints.point Y)).map G).toTruncated :=
    fun c₁ c₂ c hc => by
      obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff c₁ c₂ c).2 hc.symm
      exact ((TwoCells.nonempty_compStruct_iff _ _ _).1
        ⟨(s.map (dgPoints.point Y)).map G⟩).symm
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (E := Q)
    (homMk (V := (truncation 2).obj Q) b.toTruncated ≫
      homMk (V := (truncation 2).obj Q) ((a.map (dgPoints.point Y)).map G).toTruncated)
  have hpt : homMk (V := (truncation 2).obj Y.points) (a.map (dgPoints.point Y)).toTruncated =
      homMk (b'.map (dgPoints.point Y)).toTruncated := by
    refine (underObjects.isUniversalArrow_of_isStronglyInitial hb).homotopic
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 hf.symm)
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 (Eq.trans ?_ hf.symm))
    rw [hmap a₁ a₂ a ha, hmap b₁ b₂ b' hb']
    exact heq.symm
  have hab : homMk (V := (truncation 2).obj (dgPoints Y : SSet.{u + 1})) a.toTruncated =
      homMk b'.toTruncated := P.map_injective hpt
  -- the composites in the algebras
  obtain ⟨u, hu, ⟨cu⟩⟩ := exists_compStruct_algebraEdge_comp (a₁.map (dgPoints.algebra Y))
    (a₂.map (dgPoints.algebra Y)) ha₁ ha₂
  obtain ⟨v, hv, ⟨cv⟩⟩ := exists_compStruct_algebraEdge_comp (b₁.map (dgPoints.algebra Y))
    (b₂.map (dgPoints.algebra Y)) hb₁ hb₂
  have key : ∀ {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (c₁ : Edge d x) (c₂ : Edge x y),
      (hoFunctor.map (dgPoints.algebra Y)).toFunctor.map
          (homMk (V := (truncation 2).obj (dgPoints Y : SSet.{u + 1})) c₁.toTruncated ≫
            homMk c₂.toTruncated) =
        homMk (V := (truncation 2).obj (DGAlgebra k))
            (c₁.map (dgPoints.algebra Y)).toTruncated ≫
          homMk (c₂.map (dgPoints.algebra Y)).toTruncated :=
    fun c₁ c₂ => Functor.map_comp _ _ _
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_homMk_eq u v hu hv (by
    exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨cu⟩).symm.trans ((key a₁ a₂).symm.trans
      ((congrArg _ (ha.symm.trans (hab.trans hb'))).trans ((key b₁ b₂).trans
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨cv⟩)))))
  refine ⟨H ≫ PathForms.map p, ?_, ?_⟩
  all_goals refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))
  · exact (PathForms.eval_map p 0 _).trans
      (congrArg p.hom.toAlgHom (congrArg (fun m : R.1 ⟶ S.1 => m.hom.toAlgHom x) h₀))
  · exact (PathForms.eval_map p 1 _).trans
      (congrArg p.hom.toAlgHom (congrArg (fun m : R.1 ⟶ S.1 => m.hom.toAlgHom x) h₁))

omit [Algebra ℚ k] in
/-- **Edges with given composites.**  Out of a dg point with an arrow that is strongly initial,
every arrow to a dg point comes from an edge of dg points, over a map of their algebras. -/
theorem exists_edge_of_isStronglyInitial {Q : SSet.{u + 1}} [Quasicategory Q] {G : Y.points ⟶ Q}
    {w : Q _⦋0⦌} {d y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {b : Edge w (G.app _ ((dgPoints.point Y).app _ d))}
    (hb : IsStronglyInitial (underObjects.ofEdge (G := G) b))
    {R A : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hd : (dgPoints.algebra Y).app _ d = algebraVertex R)
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex A)
    (t : Edge w (G.app _ ((dgPoints.point Y).app _ y))) :
    ∃ (a : Edge d y) (φ : R.1 ⟶ A.1),
      (dgPoints.algebra Y).app _ a.edge = (algebraEdge φ).edge ∧
      homMk (V := (truncation 2).obj Q) b.toTruncated ≫
          homMk (V := (truncation 2).obj Q) ((a.map (dgPoints.point Y)).map G).toTruncated =
        homMk (V := (truncation 2).obj Q) t.toTruncated := by
  obtain ⟨hdq, hYq, -⟩ := id (isEquivalence_dgPoints_fst hT Y)
  have := isEquivalence_hoFunctor_map (isEquivalence_dgPoints_fst hT Y)
  let P := (hoFunctor.map (dgPoints.point Y)).toFunctor
  obtain ⟨g, ⟨s⟩⟩ := (underObjects.isUniversalArrow_of_isStronglyInitial hb).exists_compStruct t
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := (dgPoints Y : SSet.{u + 1})) (x := d) (y := y)
    (P.preimage (X := hoObj d) (Y := hoObj y)
      (homMk (V := (truncation 2).obj Y.points) g.toTruncated))
  have ha' : homMk (V := (truncation 2).obj Y.points) (a.map (dgPoints.point Y)).toTruncated =
      homMk g.toTruncated :=
    (congrArg P.map ha).trans (P.map_preimage (X := hoObj d) (Y := hoObj y) _)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((a.map (dgPoints.algebra Y)).ofEq hd hy)
  refine ⟨a, φ, hφ.symm, Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩)⟩
  exact congrArg (_ ≫ ·) (congrArg (hoFunctor.map G).toFunctor.map ha')

end Prestack

namespace SupportConditions

open Prestack

variable {B C A : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B]
  [Algebra k C] {ε : B →ₐ[k] A} (γ : B →ₐ[k] C) {n : ℕ} {b : Fin n → B}

/-- **The path of a chart.**  An edge of dg points to a chart, followed by the edge of the chart to
the level, and an edge over the resolution of another algebra, followed by a map to the level,
give a path in the exterior algebra on the generators, once their composites with a strongly
initial arrow agree. -/
theorem exists_chartPath (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hker : RingHom.ker ε = Ideal.span (Set.range b)) {D : Fin n → B →+ B}
    (hD : ∀ i x y, D i (x * y) = x * D i y + y * D i x)
    (hdual : ∀ i j, D i (b j) = if i = j then 1 else 0)
    {Y : Prestack k} {Q : SSet.{u + 1}} [Quasicategory Q] {G : Y.points ⟶ Q}
    {w : Q _⦋0⦌} {d z z' y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {bd : Edge w (G.app _ ((dgPoints.point Y).app _ d))}
    (hbd : IsStronglyInitial (underObjects.ofEdge (G := G) bd))
    {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}} {T : CommDGAlgCat.{u} k}
    {φ : R.1 ⟶ semifreeResolution T} {q : semifreeResolution T ⟶
      semifreeResolution (levelAlgebra k ε γ)}
    {ψ : R.1 ⟶ R'.1} {ρ : R'.1 ⟶ semifreeResolution (levelAlgebra k ε γ)}
    (a₁ : Edge d z) (a₂ : Edge z y) (b₁ : Edge d z') (b₂ : Edge z' y)
    (ha₁ : (dgPoints.algebra Y).app _ a₁.edge =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution T⟩) φ).edge)
    (ha₂ : (dgPoints.algebra Y).app _ a₂.edge =
      (algebraEdge (R := ⟨_, isSemifree_semifreeResolution T⟩)
        (S := ⟨_, isSemifree_semifreeResolution _⟩) q).edge)
    (hb₁ : (dgPoints.algebra Y).app _ b₁.edge = (algebraEdge ψ).edge)
    (hb₂ : (dgPoints.algebra Y).app _ b₂.edge =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) ρ).edge)
    (heq : homMk (V := (truncation 2).obj Q) bd.toTruncated ≫
        homMk (V := (truncation 2).obj Q) ((a₁.map (dgPoints.point Y)).map G).toTruncated ≫
          homMk (V := (truncation 2).obj Q) ((a₂.map (dgPoints.point Y)).map G).toTruncated =
      homMk (V := (truncation 2).obj Q) bd.toTruncated ≫
        homMk (V := (truncation 2).obj Q) ((b₁.map (dgPoints.point Y)).map G).toTruncated ≫
          homMk (V := (truncation 2).obj Q) ((b₂.map (dgPoints.point Y)).map G).toTruncated)
    {κ : T ⟶ exteriorDG k (ClassicalFibre ε γ) (Fin n → ClassicalFibre ε γ)}
    (hq : q ≫ resolutionProj _ = resolutionProj T ≫ κ ≫ chartLevelMap γ hker)
    {ρ₀ : R'.1 ⟶ exteriorDG k (ClassicalFibre ε γ) (Fin n → ClassicalFibre ε γ)}
    (hρ₀ : ρ₀ ≫ chartLevelMap γ hker = ρ ≫ resolutionProj (levelAlgebra k ε γ)) :
    ∃ H : R.1 ⟶ PathForms.obj (exteriorDG k (ClassicalFibre ε γ) (Fin n → ClassicalFibre ε γ)),
      H ≫ PathForms.eval _ 0 = φ ≫ resolutionProj T ≫ κ ∧
      H ≫ PathForms.eval _ 1 = ψ ≫ ρ₀ := by
  have := isIso_of_bijective_toAlgHom _ (bijective_chartLevelMap (k := k) γ hker hD hdual)
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_isStronglyInitial hT hbd
    (R := R) (A := ⟨_, isSemifree_semifreeResolution T⟩) (A' := R')
    (S := ⟨_, isSemifree_semifreeResolution (levelAlgebra k ε γ)⟩) a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ heq
    (resolutionProj _ ≫ inv (chartLevelMap γ hker))
  refine ⟨H, h₀.trans ?_, h₁.trans ?_⟩
  · rw [reassoc_of% hq, IsIso.hom_inv_id, Category.comp_id]
  · rw [← reassoc_of% hρ₀, IsIso.hom_inv_id, Category.comp_id]

/-- **The edge to a chart and its path.**  When the edge to the point of the level comes from an
arrow `w' ⟶ G y₀`, whose composite with the edge to the level of the chart factors through the
arrow of the chart, the point has an edge to the chart, and the two composites of algebra maps
are the ends of a path. -/
theorem exists_chartEdge_path (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hker : RingHom.ker ε = Ideal.span (Set.range b)) {D : Fin n → B →+ B}
    (hD : ∀ i x y, D i (x * y) = x * D i y + y * D i x)
    (hdual : ∀ i j, D i (b j) = if i = j then 1 else 0)
    {Y : Prestack k} {Q : SSet.{u + 1}} [Quasicategory Q] {G : Y.points ⟶ Q}
    {w w₁ w₂ : Q _⦋0⦌} {d y₀ z y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {bd : Edge w (G.app _ ((dgPoints.point Y).app _ d))}
    (hbd : IsStronglyInitial (underObjects.ofEdge (G := G) bd))
    {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}} {T : CommDGAlgCat.{u} k}
    {φ : R.1 ⟶ semifreeResolution T} {q : semifreeResolution T ⟶
      semifreeResolution (levelAlgebra k ε γ)}
    {ρ : R'.1 ⟶ semifreeResolution (levelAlgebra k ε γ)}
    {c : Edge w w₁} {b₀ : Edge w₁ (G.app _ ((dgPoints.point Y).app _ y₀))}
    {l : Edge w₁ w₂} {bR : Edge w₂ (G.app _ ((dgPoints.point Y).app _ z))}
    {bL : Edge w₂ (G.app _ ((dgPoints.point Y).app _ y))}
    (a₁ : Edge d y₀) (a₂ : Edge y₀ y) (e : Edge z y)
    (ha₁ : (dgPoints.algebra Y).app _ a₁.edge =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution T⟩) φ).edge)
    (ha₂ : (dgPoints.algebra Y).app _ a₂.edge =
      (algebraEdge (R := ⟨_, isSemifree_semifreeResolution T⟩)
        (S := ⟨_, isSemifree_semifreeResolution _⟩) q).edge)
    (hz : (dgPoints.algebra Y).app _ z = algebraVertex R')
    (he : (dgPoints.algebra Y).app _ e.edge =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) ρ).edge)
    (h₁ : homMk (V := (truncation 2).obj Q) bd.toTruncated ≫
        homMk (V := (truncation 2).obj Q) ((a₁.map (dgPoints.point Y)).map G).toTruncated =
      homMk (V := (truncation 2).obj Q) c.toTruncated ≫ homMk b₀.toTruncated)
    (h₂ : homMk (V := (truncation 2).obj Q) b₀.toTruncated ≫
        homMk (V := (truncation 2).obj Q) ((a₂.map (dgPoints.point Y)).map G).toTruncated =
      homMk (V := (truncation 2).obj Q) l.toTruncated ≫ homMk bL.toTruncated)
    (htri : Nonempty (Edge.CompStruct bR ((e.map (dgPoints.point Y)).map G) bL))
    {κ : T ⟶ exteriorDG k (ClassicalFibre ε γ) (Fin n → ClassicalFibre ε γ)}
    (hq : q ≫ resolutionProj _ = resolutionProj T ≫ κ ≫ chartLevelMap γ hker)
    {ρ₀ : R'.1 ⟶ exteriorDG k (ClassicalFibre ε γ) (Fin n → ClassicalFibre ε γ)}
    (hρ₀ : ρ₀ ≫ chartLevelMap γ hker = ρ ≫ resolutionProj (levelAlgebra k ε γ)) :
    ∃ (e₀ : Edge d z) (ψ : R.1 ⟶ R'.1)
      (H : R.1 ⟶ PathForms.obj (exteriorDG k (ClassicalFibre ε γ) (Fin n → ClassicalFibre ε γ))),
      (dgPoints.algebra Y).app _ e₀.edge = (algebraEdge ψ).edge ∧
      homMk (V := (truncation 2).obj Q) bd.toTruncated ≫
          homMk (V := (truncation 2).obj Q) ((e₀.map (dgPoints.point Y)).map G).toTruncated =
        homMk (V := (truncation 2).obj Q) c.toTruncated ≫ homMk l.toTruncated ≫
          homMk bR.toTruncated ∧
      H ≫ PathForms.eval _ 0 = φ ≫ resolutionProj T ≫ κ ∧
      H ≫ PathForms.eval _ 1 = ψ ≫ ρ₀ := by
  have hd : (dgPoints.algebra Y).app _ d = algebraVertex R :=
    ((a₁.map (dgPoints.algebra Y)).src_eq.symm.trans
      ((congrArg _ ha₁).trans (algebraEdge (S := ⟨_, isSemifree_semifreeResolution T⟩) φ).src_eq))
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq (E := Q)
    (homMk (V := (truncation 2).obj Q) c.toTruncated ≫ homMk l.toTruncated ≫ homMk bR.toTruncated)
  obtain ⟨e₀, ψ, he₀, hbe₀⟩ := exists_edge_of_isStronglyInitial hT hbd hd hz t
  rw [ht] at hbe₀
  obtain ⟨H, h₀, h₁'⟩ := exists_chartPath γ hT hker hD hdual hbd a₁ a₂ e₀ e ha₁ ha₂ he₀ he (by
    rw [reassoc_of% h₁, h₂, reassoc_of% hbe₀, (TwoCells.nonempty_compStruct_iff _ _ _).1 htri])
    hq hρ₀
  exact ⟨e₀, ψ, H, he₀, hbe₀, h₀, h₁'⟩

end SupportConditions

end DerivedGeometry

end
