/-
Loops of homotopy fixed points in one component.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathSquare
import Canon.Lemmas.HigherCat.Equivariant
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Loops of homotopy fixed points

A homotopy fixed point sends an edge of the universal space between a vertex and its translate by
an element that acts trivially to a loop. Fixed points in one component have conjugate loops, by
one path for all such edges, so the morphisms of the loops in a homotopy category are conjugate.

## Main definitions and results

* `HigherCat.homotopyFixedPoints.familyValue`: the values of a family of fixed points.
* `FusionFieldTheory.exists_iso_loops_of_π₀_mk_eq`: **conjugate loops.**
* `FusionFieldTheory.exists_iso_loops_of_comp`: along any path, for values that factor.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace
open HigherCat.homotopyFixedPoints (universalSpace)

noncomputable section

namespace HigherCat.homotopyFixedPoints

universe u

variable {G Y : SSet.{u}} [GrpObj G] [ModObj G Y]

/-- The values of a family of fixed points on the universal space. -/
def familyValue {K : SSet.{u}} (a : K ⟶ homotopyFixedPoints G Y) : universalSpace G ⊗ K ⟶ Y :=
  MonoidalClosed.uncurry (a ≫ (equivariantHom G (universalSpace G) Y).ι)

/-- The values of a family are those of its members. -/
theorem familyValue_app {K : SSet.{u}} (a : K ⟶ homotopyFixedPoints G Y) (c : SimplexCategoryᵒᵖ)
    (p : (universalSpace G).obj c) (k : K.obj c) :
    (familyValue a).app c (p, k) = (a.app c k).1.app c (𝟙 c) p :=
  rfl

/-- The values of a restricted family. -/
theorem familyValue_comp {K L : SSet.{u}} (f : L ⟶ K) (a : K ⟶ homotopyFixedPoints G Y) :
    familyValue (f ≫ a) = universalSpace G ◁ f ≫ familyValue a :=
  (congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)).trans
    (MonoidalClosed.uncurry_natural_left _ _)

/-- The values on an edge of the universal space of a fixed point. -/
def loopValue (x : (homotopyFixedPoints G Y) _⦋0⦌) (p : Δ[1] ⟶ universalSpace G) : Δ[1] ⟶ Y :=
  lift p (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫ familyValue (SSet.const x)

end HigherCat.homotopyFixedPoints

namespace FusionFieldTheory

open HigherCat.homotopyFixedPoints

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {G Y : SSet.{0}} [GrpObj G] [ModObj G Y]

/-- The translate of a vertex of the universal space by an element that acts trivially has the
value of the vertex. -/
theorem familyValue_smul {K : SSet.{0}} (a : K ⟶ homotopyFixedPoints G Y) {g : G _⦋0⦌}
    (hg : ∀ (c : SimplexCategoryᵒᵖ) (y : Y.obj c),
      smulApp G Y (G.map (c.unop.const ⦋0⦌ 0).op g) y = y)
    (v : (universalSpace G) _⦋0⦌) :
    lift (SSet.const (smulApp G (universalSpace G) g v)) (𝟙 K) ≫ familyValue a =
      lift (SSet.const v) (𝟙 K) ≫ familyValue a := by
  ext c k
  refine (familyValue_app a c _ k).trans (Eq.trans ?_ (familyValue_app a c _ k).symm)
  refine (congrArg ((a.app c k).1.app c (𝟙 c)) ?_).trans
    (((a.app c k).2 c (𝟙 c) (G.map (c.unop.const ⦋0⦌ 0).op g) _).trans (hg c _))
  exact congrArg (fun f => f (g, v))
    ((ModObj.smul (M := G) (X := universalSpace G)).naturality (c.unop.const ⦋0⦌ 0).op).symm

variable (F : Y ⟶ X.obj (op (zeroIndex (n + 1)))) (v : (universalSpace G) _⦋0⦌)

/-- The object of a fixed point at a vertex. -/
def fixedPointValue (x : (homotopyFixedPoints G Y) _⦋0⦌) : X.Obj :=
  F.app (op ⦋0⦌) (x.1.app (op ⦋0⦌) (𝟙 _) v)

omit F in
/-- The value of a fixed point at a vertex. -/
theorem lift_const_comp_familyValue_const (x : (homotopyFixedPoints G Y) _⦋0⦌) :
    lift (SSet.const v) (𝟙 (Δ[0] : SSet.{0})) ≫ familyValue (SSet.const x) =
      SSet.const (x.1.app (op ⦋0⦌) (𝟙 _) v) := by
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_const]
  exact (familyValue_app _ _ _ _).trans (congrArg₂ (fun a p => a.1.app (op ⦋0⦌) (𝟙 _) p)
    (const_app_vertex x _)
      (const_app_vertex v (SSet.stdSimplex.objEquiv.symm (𝟙 (⦋0⦌ : SimplexCategory)))))

/-- The loop of a fixed point starts and ends at its object. -/
theorem intervalVertex_comp_loopValue (x : (homotopyFixedPoints G Y) _⦋0⦌)
    (p : Δ[1] ⟶ universalSpace G) (i : Fin 2) {g : G _⦋0⦌}
    (hg : ∀ (c : SimplexCategoryᵒᵖ) (y : Y.obj c),
      smulApp G Y (G.map (c.unop.const ⦋0⦌ 0).op g) y = y)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const v)
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (smulApp G (universalSpace G) g v)) :
    intervalVertex i ≫ loopValue x p ≫ F = SSet.const (fixedPointValue F v x) := by
  have h : intervalVertex i ≫ loopValue x p =
      lift (SSet.const v) (𝟙 (Δ[0] : SSet.{0})) ≫ familyValue (SSet.const x) := by
    rw [loopValue, ← Category.assoc, comp_lift,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (intervalVertex i ≫ _) (𝟙 _)]
    fin_cases i
    · exact congrArg (fun q => lift q (𝟙 _) ≫ _) hp₀
    · exact (congrArg (fun q => lift q (𝟙 _) ≫ _) hp₁).trans (familyValue_smul _ hg v)
  rw [← Category.assoc, h, lift_const_comp_familyValue_const, SSet.const_comp]
  rfl

/-- **Conjugate loops.** Fixed points in one component have loops that one isomorphism
conjugates, for all edges from the vertex to its translates by elements acting trivially. -/
theorem exists_iso_loops_of_π₀_mk_eq {x y : (homotopyFixedPoints G Y) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    ∃ φ : hoCat.mk (fixedPointValue F v x) ≅ hoCat.mk (fixedPointValue F v y),
      ∀ (g : G _⦋0⦌) (hg : ∀ (c : SimplexCategoryᵒᵖ) (z : Y.obj c),
          smulApp G Y (G.map (c.unop.const ⦋0⦌ 0).op g) z = z)
        (p : Δ[1] ⟶ universalSpace G) (hp₀ : intervalVertex 0 ≫ p = SSet.const v)
        (hp₁ : intervalVertex 1 ≫ p = SSet.const (smulApp G (universalSpace G) g v)),
        pathHom (loopValue x p ≫ F) (intervalVertex_comp_loopValue F v x p 0 hg hp₀ hp₁)
            (intervalVertex_comp_loopValue F v x p 1 hg hp₀ hp₁) ≫ φ.hom =
          φ.hom ≫ pathHom (loopValue y p ≫ F) (intervalVertex_comp_loopValue F v y p 0 hg hp₀ hp₁)
            (intervalVertex_comp_loopValue F v y p 1 hg hp₀ hp₁) := by
  replace h := (SSet.π₀.mk_eq_mk_iff x y).1 h
  induction h with
  | refl x => exact ⟨Iso.refl _, fun g hg p hp₀ hp₁ => by simp⟩
  | symm x y _ ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨φ.symm, fun g hg p hp₀ hp₁ => ?_⟩
    rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hφ g hg p hp₀ hp₁]
  | trans x y z _ _ ih ih' =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨ψ, hψ⟩ := ih'
    refine ⟨φ ≪≫ ψ, fun g hg p hp₀ hp₁ => ?_⟩
    rw [Iso.trans_hom, reassoc_of% hφ g hg p hp₀ hp₁, hψ g hg p hp₀ hp₁, Category.assoc]
  | rel x y hxy =>
    obtain ⟨e⟩ := hxy
    let a : Δ[1] ⟶ homotopyFixedPoints G Y := SSet.yonedaEquiv.symm e.edge
    let τ : Δ[1] ⟶ Y := lift (SSet.const v) (𝟙 Δ[1]) ≫ familyValue a
    -- the loop at an end of the edge is that side of the square
    have hside : ∀ {z : (homotopyFixedPoints G Y) _⦋0⦌} (i : Fin 2),
        intervalVertex i ≫ a = SSet.const z → ∀ q : Δ[1] ⟶ universalSpace G,
          loopValue z q = lift q (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ familyValue a :=
      fun {z} i hz q => by
        rw [loopValue, ← hz, familyValue_comp, ← Category.assoc]
        refine congrArg (· ≫ _) ?_
        ext : 1 <;> simp [SSet.comp_const, intervalVertex]
    have ha₀ : intervalVertex 0 ≫ a = SSet.const x := intervalVertex_zero_comp_edge e
    have ha₁ : intervalVertex 1 ≫ a = SSet.const y := intervalVertex_one_comp_edge e
    have hv : ∀ (i : Fin 2) (z : (homotopyFixedPoints G Y) _⦋0⦌),
        intervalVertex i ≫ a = SSet.const z →
          intervalVertex i ≫ τ ≫ F = SSet.const (fixedPointValue F v z) := fun i z hz => by
      have h : intervalVertex i ≫ τ =
          lift (SSet.const v) (𝟙 (Δ[0] : SSet.{0})) ≫ familyValue (SSet.const z) := by
        rw [← hz, familyValue_comp]
        simp only [τ, ← Category.assoc]
        refine congrArg (· ≫ _) ?_
        ext : 1 <;> simp [SSet.comp_const, intervalVertex]
      rw [← Category.assoc, h, lift_const_comp_familyValue_const, SSet.const_comp]
      rfl
    have := isIso_pathHom (τ ≫ F) (hv 0 x ha₀) (hv 1 y ha₁)
    refine ⟨asIso (pathHom (τ ≫ F) (hv 0 x ha₀) (hv 1 y ha₁)), fun g hg p hp₀ hp₁ => ?_⟩
    simp only [asIso_hom]
    have hend : ∀ (i : Fin 2) (w : (universalSpace G) _⦋0⦌), intervalVertex i ≫ p = SSet.const w →
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫
            lift (fst _ _ ≫ p) (snd _ _) =
          lift (SSet.const w) (𝟙 Δ[1]) := fun i w hw => by
      have h : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : Δ[1] ⟶ Δ[1]) ≫ p =
          SSet.const w := by
        rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
          (SSet.stdSimplex.obj₀Equiv.symm i), Category.assoc, hw, SSet.comp_const]
      rw [comp_lift, lift_fst_assoc, lift_snd, h]
    refine pathHom_comp_pathHom_of_square
      (lift (fst _ _ ≫ p) (snd _ _) ≫ familyValue a ≫ F) ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _
    · rw [← Category.assoc, hend 0 v hp₀, ← Category.assoc]
    · rw [hside 1 ha₁ p, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, Category.id_comp,
        Category.assoc]
    · rw [hside 0 ha₀ p, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, Category.id_comp,
        Category.assoc]
    · rw [← Category.assoc, hend 1 _ hp₁, ← Category.assoc, familyValue_smul a hg v]

/-- **Conjugate loops of a factoring fixed point.** When the values of a fixed point factor
through those of one in a space in which triangles fill, its loops may be taken along any path
between the same vertices. -/
theorem exists_iso_loops_of_comp {S : SSet.{0}} [ModObj G S]
    (hS : ∀ σ : (∂Δ[2] : SSet.{0}) ⟶ S, ∃ τ : Δ[2] ⟶ S, ∂Δ[2].ι ≫ τ = σ) (R : S ⟶ Y)
    (u : (homotopyFixedPoints G S) _⦋0⦌) {x y : (homotopyFixedPoints G Y) _⦋0⦌}
    (hx : familyValue (SSet.const x : Δ[0] ⟶ homotopyFixedPoints G Y) =
      familyValue (SSet.const u : Δ[0] ⟶ homotopyFixedPoints G S) ≫ R)
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    ∃ ψ : hoCat.mk ((R ≫ F).app (op ⦋0⦌) (u.1.app (op ⦋0⦌) (𝟙 _) v)) ≅
        hoCat.mk (fixedPointValue F v y),
      ∀ (g : G _⦋0⦌) (hg : ∀ (c : SimplexCategoryᵒᵖ) (z : Y.obj c),
          smulApp G Y (G.map (c.unop.const ⦋0⦌ 0).op g) z = z)
        (p : Δ[1] ⟶ universalSpace G) (hp₀ : intervalVertex 0 ≫ p = SSet.const v)
        (hp₁ : intervalVertex 1 ≫ p = SSet.const (smulApp G (universalSpace G) g v))
        (π : Δ[1] ⟶ S) (_ : intervalVertex 0 ≫ π = SSet.const (u.1.app (op ⦋0⦌) (𝟙 _) v))
        (_ : intervalVertex 1 ≫ π = SSet.const (smulApp G S g (u.1.app (op ⦋0⦌) (𝟙 _) v)))
        (hl₀ : intervalVertex 0 ≫ π ≫ R ≫ F =
          SSet.const ((R ≫ F).app (op ⦋0⦌) (u.1.app (op ⦋0⦌) (𝟙 _) v)))
        (hl₁ : intervalVertex 1 ≫ π ≫ R ≫ F =
          SSet.const ((R ≫ F).app (op ⦋0⦌) (u.1.app (op ⦋0⦌) (𝟙 _) v))),
        pathHom (π ≫ R ≫ F) hl₀ hl₁ ≫ ψ.hom =
          ψ.hom ≫ pathHom (loopValue y p ≫ F) (intervalVertex_comp_loopValue F v y p 0 hg hp₀ hp₁)
            (intervalVertex_comp_loopValue F v y p 1 hg hp₀ hp₁) := by
  have hbase : fixedPointValue F v x = (R ≫ F).app (op ⦋0⦌) (u.1.app (op ⦋0⦌) (𝟙 _) v) := by
    have e := congrArg (lift (SSet.const v) (𝟙 (Δ[0] : SSet.{0})) ≫ ·) hx
    simp only [← Category.assoc, lift_const_comp_familyValue_const, SSet.const_comp] at e
    exact congrArg (F.app (op ⦋0⦌)) (eq_of_const_eq e)
  obtain ⟨ψ, hψ⟩ := exists_iso_loops_of_π₀_mk_eq F v h
  refine ⟨eqToIso (congrArg hoCat.mk hbase.symm) ≪≫ ψ,
    fun g hg p hp₀ hp₁ π hπ₀ hπ₁ hl₀ hl₁ => ?_⟩
  have hloop : loopValue x p ≫ F = loopValue u p ≫ R ≫ F := by
    simp only [loopValue, hx, Category.assoc]
  have hu₀ : intervalVertex 0 ≫ loopValue u p =
      SSet.const (u.1.app (op ⦋0⦌) (𝟙 _) v) := by
    rw [loopValue, ← Category.assoc, comp_lift,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (intervalVertex 0 ≫ _) (𝟙 _), hp₀,
      lift_const_comp_familyValue_const]
  have hu₁ : intervalVertex 1 ≫ loopValue u p =
      SSet.const (smulApp G S g (u.1.app (op ⦋0⦌) (𝟙 _) v)) := by
    rw [loopValue, ← Category.assoc, comp_lift,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (intervalVertex 1 ≫ _) (𝟙 _), hp₁,
      lift_const_comp_familyValue_const]
    exact congrArg SSet.const (u.2 _ _ g v)
  have hend : (R ≫ F).app (op ⦋0⦌) (smulApp G S g (u.1.app (op ⦋0⦌) (𝟙 _) v)) =
      (R ≫ F).app (op ⦋0⦌) (u.1.app (op ⦋0⦌) (𝟙 _) v) := by
    exact eq_of_const_eq (((congrArg (· ≫ R ≫ F) hπ₁).trans
      (SSet.const_comp _ _)).symm.trans ((Category.assoc _ _ _).trans hl₁))
  have hm₀ : intervalVertex 0 ≫ loopValue u p ≫ R ≫ F =
      SSet.const ((R ≫ F).app (op ⦋0⦌) (u.1.app (op ⦋0⦌) (𝟙 _) v)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R ≫ F) hu₀).trans (SSet.const_comp _ _))
  have hm₁ : intervalVertex 1 ≫ loopValue u p ≫ R ≫ F =
      SSet.const ((R ≫ F).app (op ⦋0⦌) (u.1.app (op ⦋0⦌) (𝟙 _) v)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R ≫ F) hu₁).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const hend)))
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (((congrArg
    (eqToHom (congrArg hoCat.mk hbase.symm) ≫ ·) (hψ g hg p hp₀ hp₁))).trans
      (Category.assoc _ _ _).symm))
  refine Eq.trans (congrArg (· ≫ ψ.hom) ?_) (Category.assoc _ _ _)
  exact (congrArg (· ≫ eqToHom (congrArg hoCat.mk hbase.symm))
    (pathHom_eq_of_eq_ends hS (R ≫ F) hπ₀ hπ₁ hu₀ hu₁ rfl hend)).trans
      (pathHom_comp_eqToHom hloop.symm hbase.symm hbase.symm hm₀ hm₁ _ _)

end FusionFieldTheory
