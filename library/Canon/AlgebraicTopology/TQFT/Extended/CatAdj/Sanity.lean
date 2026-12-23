import Canon.AlgebraicTopology.TQFT.Extended.CatAdj
import Canon.AlgebraicTopology.Quasicategory.NCategory.Lurie.Sanity
import Mathlib.CategoryTheory.Profunctor.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

universe w v u

namespace CategoryTheory.InftyNCategory.CatAdjSanity

open NFoldSimplicialObject

variable {m : ℕ}

/-- The interval of `Cat^Adj_(∞,m+1)` lies in the first direction: `discreteFirst X` at a
multi-index depends only on its first entry. -/
theorem discreteFirst_obj_congr (X : SSet.{u}) (k k' : Fin (m + 1) → SimplexCategoryᵒᵖ)
    (h : k 0 = k' 0) : ((discreteFirst m).obj X).obj k = ((discreteFirst m).obj X).obj k' := by
  change TopCat.toDeltaGenerated.obj (TopCat.discrete.obj (X.obj (k 0))) =
    TopCat.toDeltaGenerated.obj (TopCat.discrete.obj (X.obj (k' 0)))
  rw [h]

/-- Non-instance (the fibres lie over distinct vertices of `Δ¹`): in the collage of a
correspondence `C → D`, no object of the source `C` is identified with an object of the
target `D`. -/
theorem inclSource_ne_inclTarget {C D : InftyNCategory.{u} (m + 1)} (Z : Correspondence C D)
    (x : C.obj.obj fun _ => op ⦋0⦌) (y : D.obj.obj fun _ => op ⦋0⦌) :
    (Z.inclSource.app _).hom.hom x ≠ (Z.inclTarget.app _).hom.hom y := by
  intro h
  have hs := congrArg (fun f => (f.app (fun _ => op ⦋0⦌)).hom.hom x) Z.isPullback_source.w
  have ht := congrArg (fun f => (f.app (fun _ => op ⦋0⦌)).hom.hom y) Z.isPullback_target.w
  have h1 := congrArg (fun z => SSet.stdSimplex.obj₀Equiv (n := 1)
    ((Z.proj.app (fun _ => op ⦋0⦌)).hom.hom z)) h
  change SSet.stdSimplex.obj₀Equiv ((Z.inclSource ≫ Z.proj).app _ |>.hom.hom x) =
    SSet.stdSimplex.obj₀Equiv ((Z.inclTarget ≫ Z.proj).app _ |>.hom.hom y) at h1
  rw [Z.isPullback_source.w, Z.isPullback_target.w] at h1
  change SSet.stdSimplex.obj₀Equiv ((SSet.const ((SSet.stdSimplex.obj₀Equiv (n := 1)).symm 1) :
      Δ[0] ⟶ Δ[1]).app (op ⦋0⦌) ((Z.toPointSource.app _).hom.hom x)) =
    SSet.stdSimplex.obj₀Equiv ((SSet.const ((SSet.stdSimplex.obj₀Equiv (n := 1)).symm 0) :
      Δ[0] ⟶ Δ[1]).app (op ⦋0⦌) ((Z.toPointTarget.app _).hom.hom y)) at h1
  simp only [Nat.reduceAdd, Fin.isValue, SSet.stdSimplex.obj₀Equiv_symm_apply, SSet.const_app,
    SimplexCategory.const_eq_id, op_id, Functor.map_id, id_apply, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk, SSet.stdSimplex.obj₀Equiv_apply] at h1
  exact absurd h1 (by decide)

end CategoryTheory.InftyNCategory.CatAdjSanity

namespace CategoryTheory.EnrichedCategory.CatAdjSanity

/-- The identity correspondence of a `V`-category `C`: the hom-bimodule `P(c, c') = C(c', c)`,
with both actions given by composition (an inhabitant of `Correspondence V C C` for every `V`). -/
def homCorrespondence (V : Type v) [Category.{w} V] [MonoidalCategory V] (C : Type u)
    [EnrichedCategory V C] : Correspondence V C C where
  obj c d := d ⟶[V] c
  actSource c c' d := eComp V d c c'
  actTarget c d d' := eComp V d' d c
  actSource_id c d := e_comp_id V d c
  actTarget_id c d := e_id_comp V d c
  actSource_comp c c' c'' d := (e_assoc' V d c c' c'').symm
  actTarget_comp c d d' d'' := (e_assoc V d'' d' d c).symm
  act_comm c c' d d' := e_assoc V d' d c c'

variable (C D : Type u) [EnrichedCategory (Type v) C] [EnrichedCategory (Type v) D]

/-- Agreement with Mathlib (`S = Set`): `Set`-enriched correspondences `C → D` are exactly
Mathlib's profunctors `C ⥤ Dᵒᵖ ⥤ Type` (`ProfunctorCore`) between the underlying ordinary
categories; the profunctor's action of `(f, g)` is the right action by `f` after the left action
by `g`. -/
def profunctorCoreEquiv :
    letI := categoryOfEnrichedCategoryType C
    letI := categoryOfEnrichedCategoryType D
    Correspondence (Type v) C D ≃ ProfunctorCore.{v} C D :=
  letI := categoryOfEnrichedCategoryType C
  letI := categoryOfEnrichedCategoryType D
  { toFun P :=
      { obj := P.obj
        map f g := TypeCat.ofHom fun p => P.actSource _ _ _ (P.actTarget _ _ _ (g, p), f)
        map_id X Y := by
          ext p
          exact (ConcreteCategory.congr_hom (P.actSource_id X Y) _).trans
            (ConcreteCategory.congr_hom (P.actTarget_id X Y) p)
        map_comp {X₁ X₂ X₃ Y₁ Y₂ Y₃} f f' g g' := by
          ext p
          have hS : P.actSource X₂ X₃ Y₁ (P.actSource X₁ X₂ Y₁
              (P.actTarget X₁ Y₂ Y₁ (g, P.actTarget X₁ Y₃ Y₂ (g', p)), f), f') =
              P.actSource X₁ X₃ Y₁ (P.actTarget X₁ Y₂ Y₁ (g, P.actTarget X₁ Y₃ Y₂ (g', p)),
                f ≫ f') :=
            ConcreteCategory.congr_hom (P.actSource_comp X₁ X₂ X₃ Y₁)
              (((_, f), f') : (P.obj X₁ Y₁ × (X₁ ⟶[Type v] X₂)) × (X₂ ⟶[Type v] X₃))
          have hT : P.actTarget X₁ Y₂ Y₁ (g, P.actTarget X₁ Y₃ Y₂ (g', p)) =
              P.actTarget X₁ Y₃ Y₁ (g ≫ g', p) :=
            ConcreteCategory.congr_hom (P.actTarget_comp X₁ Y₃ Y₂ Y₁)
              ((g, (g', p)) : (Y₁ ⟶[Type v] Y₂) × ((Y₂ ⟶[Type v] Y₃) × P.obj X₁ Y₃))
          have hC : P.actSource X₁ X₂ Y₁ (P.actTarget X₁ Y₂ Y₁ (g, P.actTarget X₁ Y₃ Y₂ (g', p)), f)
              = P.actTarget X₂ Y₂ Y₁ (g, P.actSource X₁ X₂ Y₂ (P.actTarget X₁ Y₃ Y₂ (g', p), f)) :=
            ConcreteCategory.congr_hom (P.act_comm X₁ X₂ Y₂ Y₁)
              ((g, (_, f)) : (Y₁ ⟶[Type v] Y₂) × (P.obj X₁ Y₂ × (X₁ ⟶[Type v] X₂)))
          change P.actSource X₁ X₃ Y₁ (P.actTarget X₁ Y₃ Y₁ (g ≫ g', p), f ≫ f') =
            P.actSource X₂ X₃ Y₁ (P.actTarget X₂ Y₂ Y₁
              (g, P.actSource X₁ X₂ Y₂ (P.actTarget X₁ Y₃ Y₂ (g', p), f)), f')
          rw [← hC, hS, hT] }
    invFun Q :=
      { obj := Q.obj
        actSource c c' d := TypeCat.ofHom fun p => Q.map p.2 (𝟙 d) p.1
        actTarget c d d' := TypeCat.ofHom fun p => Q.map (𝟙 c) p.1 p.2
        actSource_id c d := by
          ext p
          exact ConcreteCategory.congr_hom (Q.map_id c d) p
        actTarget_id c d := by
          ext p
          exact ConcreteCategory.congr_hom (Q.map_id c d) p
        actSource_comp c c' c'' d := by
          ext x
          exact (ConcreteCategory.congr_hom (Q.map_comp_id d x.1.2 x.2) x.1.1).symm
        actTarget_comp c d d' d'' := by
          ext x
          exact (ConcreteCategory.congr_hom (Q.map_id_comp c x.1 x.2.1) x.2.2).symm
        act_comm c c' d d' := by
          ext x
          exact (ConcreteCategory.congr_hom (Q.map_lid_comp_map_rid x.2.2 x.1) x.2.1).trans
            (ConcreteCategory.congr_hom (Q.map_rid_comp_map_lid x.2.2 x.1) x.2.1).symm }
    left_inv P := by
      rcases P with ⟨obj, S, T, hS, hT, -, -, -⟩
      dsimp only
      congr 1
      · funext c c' d
        ext x
        exact congrArg (fun q => S c c' d (q, x.2)) (ConcreteCategory.congr_hom (hT c d) x.1)
      · funext c d d'
        ext x
        exact ConcreteCategory.congr_hom (hS c d') (T c d d' x)
    right_inv Q := by
      rcases Q with ⟨obj, map, hid, hcomp⟩
      dsimp only
      congr 1
      funext X X' Y Y' f g
      ext p
      exact ConcreteCategory.congr_hom
        (ProfunctorCore.map_lid_comp_map_rid ⟨obj, map, hid, hcomp⟩ f g) p }

end CategoryTheory.EnrichedCategory.CatAdjSanity

namespace CategoryTheory.CatAdjSanity

open Limits Opposite Simplicial SimplexCategory unitInterval Topology
open NFoldSimplicialObject

/-- Identities are weak homotopy equivalences. -/
theorem weq_id (X : DeltaGenerated.{0}) : DeltaGenerated.weakHomotopyEquivalences (𝟙 X) := by
  refine ⟨⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩, fun n x => ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩⟩
  · induction a
    induction b
    exact h
  · induction b
    rfl
  · revert h
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) b
      fun _ => rfl

/-- The unit interval is path connected. -/
theorem pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- A bijection onto a space in which every path is constant is a weak equivalence. -/
theorem weq_of_bijective {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : Function.Bijective f.hom.hom) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    exact congrArg _ (hf.1 (hB _ _ (Quotient.exact h)))
  · induction b with | mk b => ?_
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨.mk a, rfl⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have hpq : p = q := Subtype.ext (ContinuousMap.ext fun c => hf.1 (hB _ _
      ⟨⟨⟨fun t => H (t, c), by fun_prop⟩, H.apply_zero c, H.apply_one c⟩⟩))
    rw [hpq]
  · induction b using Quotient.inductionOn' with | h q => ?_
    let c₀ : Fin n → I := fun _ => 0
    have : PathConnectedSpace I := pathConnectedSpace_unitInterval
    have hq : ∀ c, q c = q c₀ := fun c => hB _ _
      ((PathConnectedSpace.joined c c₀).map q.1.continuous)
    obtain ⟨a, ha⟩ := hf.2 (q c₀)
    refine ⟨Quotient.mk' ⟨ContinuousMap.const _ a, fun t ht => hf.1 ?_⟩, ?_⟩
    · exact ha.trans ((hq t).symm.trans (q.2 t ht))
    · refine congrArg (Quotient.mk' (s := GenLoop.Homotopic.setoid (Fin n) (f.hom.hom x)))
        (Subtype.ext (ContinuousMap.ext fun c => ?_))
      exact ha.trans (hq c).symm

/-- In the Delta-generated coreflection of a discrete space every path is constant. -/
theorem eq_of_joined_discrete {Y : Type}
    (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Y)) (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  have := PreconnectedSpace.constant (Y := TopCat.discrete.obj Y) (α := I) inferInstance
    ((DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.discrete.obj Y)).hom.comp
      γ.toContinuousMap).continuous (x := 0) (y := 1)
  simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, γ.source, γ.target] at this
  exact this

/-- In the Delta-generated coreflection of a space whose paths are constant, every path
is constant. -/
theorem eq_of_joined_coreflect {T : TopCat.{0}} (hT : ∀ a b : T, Joined a b → a = b)
    (a b : TopCat.toDeltaGenerated.obj T) (h : Joined a b) : a = b :=
  hT a b (h.map (DeltaGenerated.coreflectorAdjunction.counit.app T).hom.continuous)

/-- The class `[f] ∈ π₀ Map(x, y)` of an edge with endpoints `(x, y)`. -/
def cls (X : SimplicialObject TopCat.{0}) (f : X _⦋1⦌) {x y : X _⦋0⦌}
    (h : (X.δ 1 f, X.δ 0 f) = (x, y)) : ZerothHomotopy (X.MappingSpace x y) :=
  ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
    (ContinuousMap.const PUnit (x, y)) ⟨(f, PUnit.unit), h⟩)

/-- Every 2-simplex witnesses the composite of its faces. -/
theorem composes_of_faces (X : SimplicialObject TopCat.{0}) (s : X _⦋2⦌) {x y z : X _⦋0⦌}
    {a : ZerothHomotopy (X.MappingSpace x y)} {b : ZerothHomotopy (X.MappingSpace y z)}
    {c : ZerothHomotopy (X.MappingSpace x z)} (ha : X.IsClassOf (X.δ 2 s) a)
    (hb : X.IsClassOf (X.δ 0 s) b) (hc : X.IsClassOf (X.δ 1 s) c) : X.Composes a b c := by
  obtain ⟨h₁, rfl⟩ := ha
  obtain ⟨h₂, rfl⟩ := hb
  obtain ⟨h₃, rfl⟩ := hc
  exact ⟨s, ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 2 s, PUnit.unit), h₁⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 0 s, PUnit.unit), h₂⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 1 s, PUnit.unit), h₃⟩, rfl, rfl, rfl,
    fun _ => ⟨(congrArg _root_.Prod.fst h₁).trans (congrArg _root_.Prod.fst h₃).symm,
      (congrArg _root_.Prod.snd h₁).trans (congrArg _root_.Prod.fst h₂).symm,
      (congrArg _root_.Prod.snd h₂).trans (congrArg _root_.Prod.snd h₃).symm⟩, rfl, rfl, rfl⟩

/-- Identities `s₀ x` are invertible in every simplicial space. -/
theorem isInvertible_σ (X : SimplicialObject TopCat.{0}) (x : X _⦋0⦌) :
    X.IsInvertible (X.σ 0 x) := by
  have h₀ : X.δ 0 (X.σ 0 x) = x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 0) (i := 0)) x
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have h₁ : X.δ 1 (X.σ 0 x) = x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 0) (i := 0)) x
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₀ : X.δ 0 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 1) (i := 0)) (X.σ 0 x)
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₁ : X.δ 1 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 1) (i := 0)) (X.σ 0 x)
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₂ : X.δ 2 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom
      (X.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)) (X.σ 0 x)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h₁] at this
    exact this
  have hx : (X.δ 1 (X.σ 0 x), X.δ 0 (X.σ 0 x)) = (x, x) := _root_.Prod.ext h₁ h₀
  have ha : X.IsClassOf (X.σ 0 x) (cls X _ hx) := ⟨hx, rfl⟩
  have hc : X.Composes (cls X _ hx) (cls X _ hx) (cls X _ hx) :=
    composes_of_faces X _ (by rw [k₂]; exact ha) (by rw [k₀]; exact ha) (by rw [k₁]; exact ha)
  exact ⟨x, x, _, _, _, _, ha, ha, ha, hc, hc⟩

variable (P : Type) [PartialOrder P]

/-- The nerve of a poset `P`: `k`-simplices are monotone maps `[k] → P`. -/
abbrev nerveP : SimplexCategoryᵒᵖ ⥤ Type :=
  { obj := fun k => Fin (k.unop.len + 1) →o P
    map := fun f => TypeCat.ofHom fun v => v.comp f.unop.toOrderHom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The nerve of `P` as a simplicial space with discrete levels. -/
abbrev nerveSp : SimplexCategoryᵒᵖ ⥤ DeltaGenerated.{0} :=
  nerveP P ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- The nerve of `P`, read as a simplicial object of `TopCat`. -/
abbrev nerveTop : SimplicialObject TopCat.{0} :=
  nerveSp P ⋙ DeltaGenerated.deltaGeneratedToTop

variable {P}

/-- A `k`-simplex of the nerve as a monotone map `[k] → P`. -/
def sval {k : ℕ} (v : nerveTop P _⦋k⦌) : Fin (k + 1) →o P := v

/-- Every path in a level of the nerve is constant. -/
theorem nerveTop_joined {k : ℕ} (a b : nerveTop P _⦋k⦌) (h : Joined a b) : a = b :=
  eq_of_joined_discrete (Y := Fin (k + 1) →o P) a b h

/-- A map `I → X_k` into the nerve is constant. -/
theorem nerveTop_const {k : ℕ} (γ : C(I, nerveTop P _⦋k⦌)) (t : I) : γ t = γ 0 := by
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  exact nerveTop_joined _ _ ((PathConnectedSpace.joined t 0).map γ.continuous)

/-- The source vertex of an edge. -/
theorem sval_δ_one (f : nerveTop P _⦋1⦌) : sval ((nerveTop P).δ 1 f) 0 = sval f 0 := rfl

/-- The target vertex of an edge. -/
theorem sval_δ_zero (f : nerveTop P _⦋1⦌) : sval ((nerveTop P).δ 0 f) 0 = sval f 1 := rfl

/-- Vertices are determined by their value. -/
theorem vertex_ext {x y : nerveTop P _⦋0⦌} (h : sval x 0 = sval y 0) : x = y := by
  have h' : ∀ i : Fin 1, sval x i = sval y i := fun i => by rw [Fin.fin_one_eq_zero i]; exact h
  exact (OrderHom.ext _ _ (funext h') : sval x = sval y)

/-- Two edges with the same vertices are equal. -/
theorem edge_ext {f g : nerveTop P _⦋1⦌} (h₀ : sval f 0 = sval g 0)
    (h₁ : sval f 1 = sval g 1) : f = g := by
  have h' : ∀ i : Fin 2, sval f i = sval g i := fun i => by
    fin_cases i
    exacts [h₀, h₁]
  exact (OrderHom.ext _ _ (funext h') : sval f = sval g)

/-- An invertible edge of the nerve of a poset has equal endpoints. -/
theorem sval_eq_of_isInvertible (f : nerveTop P _⦋1⦌) (hf : (nerveTop P).IsInvertible f) :
    sval f 0 = sval f 1 := by
  obtain ⟨x, y, a, b, -, -, ⟨hf, -⟩, -, -, -, -⟩ := hf
  obtain ⟨q, -⟩ := Quotient.exists_rep b
  obtain ⟨⟨γ, g, _⟩, hγ₀, hγ₁⟩ := q
  have e₁ : (γ 0).1 = (γ 1).1 := nerveTop_joined _ _
    ⟨⟨⟨fun t => (γ t).1, by fun_prop⟩, rfl, rfl⟩⟩
  have e₂ : (γ 0).2 = (γ 1).2 := nerveTop_joined _ _
    ⟨⟨⟨fun t => (γ t).2, by fun_prop⟩, rfl, rfl⟩⟩
  rw [hγ₀, hγ₁] at e₁ e₂
  have hx := congrArg (fun v => sval v 0) (congrArg _root_.Prod.fst hf)
  have hy := congrArg (fun v => sval v 0) (congrArg _root_.Prod.snd hf)
  have g₀ := congrArg (fun v => sval v 0) e₁
  have g₁ := congrArg (fun v => sval v 0) e₂
  simp only [sval_δ_one, sval_δ_zero] at hx hy g₀ g₁
  have g₀' : sval g 0 = sval y 0 := g₀
  have g₁' : sval g 1 = sval x 0 := g₁
  have hg : sval g 0 ≤ sval g 1 := (sval g).monotone (by decide)
  refine le_antisymm ((sval f).monotone (by decide)) ?_
  rw [hx, hy, ← g₀', ← g₁']
  exact hg

/-- The discrete nerve of a poset is a Segal space. -/
theorem isSegalSpace_nerveTop : (nerveTop P).IsSegalSpace := by
  intro m
  refine weq_of_bijective _ (eq_of_joined_coreflect fun a b ⟨γ⟩ => ?_) ⟨fun s s' h => ?_, ?_⟩
  · refine Subtype.ext (_root_.Prod.ext (funext fun i => nerveTop_joined _ _
      (Joined.map ⟨γ⟩ (f := fun e => e.1.1 i) (by fun_prop))) (funext fun i =>
        ContinuousMap.ext fun t => nerveTop_joined _ _
          (Joined.map ⟨γ⟩ (f := fun e => e.1.2 i t) (by fun_prop))))
  · have he : ∀ i : Fin (m + 1),
        (nerveTop P).map (mkOfSucc i).op s = (nerveTop P).map (mkOfSucc i).op s' :=
      fun i => congrFun (congrArg _root_.Prod.fst (congrArg Subtype.val h)) i
    have hj : ∀ j, sval s j = sval s' j := fun j => by
      induction j using Fin.cases with
      | zero => exact congrArg (fun v : nerveTop P _⦋1⦌ => sval v 0) (he 0)
      | succ i => exact congrArg (fun v : nerveTop P _⦋1⦌ => sval v 1) (he i)
    exact (OrderHom.ext _ _ (funext hj) : sval s = sval s')
  · rintro ⟨⟨e, γ⟩, hγ⟩
    have hv : ∀ k : Fin m, sval (e k.castSucc) 1 = sval (e k.succ) 0 := fun k => by
      have h := nerveTop_const (γ k) 1
      rw [(hγ k).1, (hγ k).2] at h
      exact (congrArg (fun v => sval v 0) h).symm
    let F : Fin (m + 2) → P := Fin.cases (sval (e 0) 0) (fun i => sval (e i) 1)
    have hF : ∀ i : Fin (m + 1), F i.castSucc = sval (e i) 0 := fun i => by
      induction i using Fin.cases with
      | zero => rfl
      | succ k => exact hv k
    have hmono : Monotone F := Fin.monotone_iff_le_succ.2 fun i => by
      rw [hF]
      exact (sval (e i)).monotone (by decide)
    let s : nerveTop P _⦋m + 1⦌ := (⟨F, hmono⟩ : Fin (m + 2) →o P)
    have hedge : ∀ i : Fin (m + 1), (nerveTop P).map (mkOfSucc i).op s = e i := fun i =>
      edge_ext (hF i) rfl
    refine ⟨s, Subtype.ext (_root_.Prod.ext (funext hedge) (funext fun i =>
      ContinuousMap.ext fun t => ?_))⟩
    change (nerveTop P).δ 0 ((nerveTop P).map (mkOfSucc i.castSucc).op s) = γ i t
    rw [hedge, nerveTop_const (γ i) t, (hγ i).1]

/-- The discrete nerve of a poset is complete (its invertible edges are degenerate). -/
theorem isComplete_nerveTop : (nerveTop P).IsComplete := by
  refine ⟨fun x => isInvertible_σ _ x, weq_of_bijective _
    (eq_of_joined_coreflect fun a b h => Subtype.ext (nerveTop_joined _ _
      (h.map continuous_subtype_val))) ⟨fun x y h => vertex_ext
        (congrArg (fun v : (nerveTop P).invertibles => sval v.1 0) h), ?_⟩⟩
  rintro ⟨f, hf⟩
  exact ⟨(nerveTop P).δ 1 f, Subtype.ext (edge_ext rfl (sval_eq_of_isInvertible f hf))⟩

variable (Q : Type) [PartialOrder Q]

/-- The projection `N(Q × [1]) → Δ¹` (second coordinate). -/
def projS : nerveP (Q × Fin 2) ⟶ Δ[1] where
  app k := TypeCat.ofHom fun v => SSet.stdSimplex.objMk (OrderHom.snd.comp v)

/-- The inclusion `N(Q) → N(Q × [1])` of the fibre over `i`. -/
def inclS (i : Fin 2) : nerveP Q ⟶ nerveP (Q × Fin 2) where
  app k := TypeCat.ofHom fun v => (OrderHom.id.prod (OrderHom.const Q i)).comp v

/-- The retraction `N(Q × [1]) → N(Q)` (first coordinate). -/
def retrS : nerveP (Q × Fin 2) ⟶ nerveP Q where
  app k := TypeCat.ofHom fun v => OrderHom.fst.comp v

/-- The map `N(Q) → Δ⁰`. -/
def toPtS : nerveP Q ⟶ Δ[0] where
  app k := TypeCat.ofHom fun _ => SSet.stdSimplex.objMk (OrderHom.const _ 0)

/-- The inclusion of a fibre followed by the retraction is the identity. -/
theorem inclS_retrS (i : Fin 2) : inclS Q i ≫ retrS Q = 𝟙 _ := rfl

variable (P) in
/-- The one-direction slice of `discreteFirst 0` of the nerve is the nerve. -/
theorem nerve1_slice (G : Fin 1 → (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ)) :
    Functor.pi' G ⋙ (discreteFirst 0).obj (nerveP P) ⋙ DeltaGenerated.deltaGeneratedToTop =
      G 0 ⋙ nerveTop P := rfl

variable (P) in
/-- The discrete nerve of a poset is a complete 1-fold Segal space. -/
theorem isCompleteSegalSpace_nerve1 :
    NFoldSimplicialObject.IsCompleteSegalSpace ((discreteFirst 0).obj (nerveP P)) := by
  refine ⟨⟨fun p k => ?_, fun p k => ?_⟩, fun p k => ?_⟩
  · rw [nerve1_slice]
    fin_cases p
    exact isSegalSpace_nerveTop
  · intro k'
    fin_cases p
    show DeltaGenerated.weakHomotopyEquivalences ((nerveSp P).map (𝟙 (op ⦋0⦌)))
    rw [CategoryTheory.Functor.map_id]
    exact weq_id _
  · rw [nerve1_slice]
    fin_cases p
    exact isComplete_nerveTop

variable (P) in
/-- A poset as an (∞,1)-category: its discrete nerve. -/
noncomputable abbrev posetCat : InftyNCategory.{0} 1 :=
  ⟨(discreteFirst 0).obj (nerveP P), isCompleteSegalSpace_nerve1 P⟩

/-- Maps to the point `discreteFirst 0 Δ⁰` are equal. -/
theorem toPt_ext {X : NFoldSimplicialObject 1 DeltaGenerated.{0}}
    (a b : X ⟶ (discreteFirst 0).obj Δ[0]) : a = b := by
  ext k p
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The fibre of `N(Q × [1]) → Δ¹` over the vertex `i` is `N(Q)`. -/
theorem isPullback_fibre (i : Fin 2) :
    IsPullback ((discreteFirst 0).map (inclS Q i)) ((discreteFirst 0).map (toPtS Q))
      ((discreteFirst 0).map (projS Q))
      ((discreteFirst 0).map (SSet.const ((SSet.stdSimplex.obj₀Equiv (n := 1)).symm i) :
        Δ[0] ⟶ Δ[1])) := by
  have w : (discreteFirst 0).map (inclS Q i) ≫ (discreteFirst 0).map (projS Q) =
      (discreteFirst 0).map (toPtS Q) ≫ (discreteFirst 0).map
        (SSet.const ((SSet.stdSimplex.obj₀Equiv (n := 1)).symm i) : Δ[0] ⟶ Δ[1]) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => s.fst ≫ (discreteFirst 0).map (retrS Q))
    (fun s => ?_) (fun s => toPt_ext _ _) (fun s m hm _ => ?_)⟩⟩
  · ext k x
    have h := congrArg (fun f => SSet.stdSimplex.asOrderHom ((f.app k).hom.hom x)) s.condition
    change OrderHom.snd.comp ((s.fst.app k).hom.hom x) = OrderHom.const _ i at h
    change (OrderHom.id.prod (OrderHom.const Q i)).comp
      (OrderHom.fst.comp ((s.fst.app k).hom.hom x)) = (s.fst.app k).hom.hom x
    ext j
    · rfl
    · exact congrArg (fun f => ((f j : Fin 2) : ℕ)) h.symm
  · rw [← hm, Category.assoc, ← Functor.map_comp, inclS_retrS, CategoryTheory.Functor.map_id,
      Category.comp_id]

/-- The identity correspondence `Q → Q` of a poset: the collage `Q × [1]` over `Δ¹`. -/
noncomputable def idCorrespondence :
    InftyNCategory.Correspondence (posetCat Q) (posetCat Q) where
  total := posetCat (Q × Fin 2)
  proj := (discreteFirst 0).map (projS Q)
  inclTarget := (discreteFirst 0).map (inclS Q 0)
  inclSource := (discreteFirst 0).map (inclS Q 1)
  toPointTarget := (discreteFirst 0).map (toPtS Q)
  toPointSource := (discreteFirst 0).map (toPtS Q)
  isPullback_target := isPullback_fibre Q 0
  isPullback_source := isPullback_fibre Q 1

/-- Witness for `InftyNCategory.Correspondence`: the identity correspondence of the walking arrow
`[1]` (Lurie, §4.4, p. 107: the bimodule `Hom_[1](d, c)`), with collage `[1] × [1]` over `Δ¹`.
Catalogue: qt-con-symmetric-monoidal-n-category-cat-adj-n-with-duals. -/
noncomputable def idCorrespondenceArrow_prepWitness :
    InftyNCategory.Correspondence (posetCat (Fin 2)) (posetCat (Fin 2)) :=
  idCorrespondence (Fin 2)

/-- Witness for `EnrichedCategory.Correspondence`: `S = Set`, the identity correspondence of the
walking arrow `[1]` as a `Set`-enriched category, the hom-bimodule `P(c, d) = Hom_[1](d, c)`
(Lurie, Remark 4.4.12, p. 108); its values are a point at `(1, 0)` and empty at `(0, 1)`.
Catalogue: qt-def-s-enriched-n-categories-and-cat-adj-s-n. -/
def homArrow_prepWitness :
    @EnrichedCategory.Correspondence (Type) _ _ (Fin 2) (Fin 2)
      (enrichedCategoryTypeOfCategory (Fin 2)) (enrichedCategoryTypeOfCategory (Fin 2)) :=
  @EnrichedCategory.CatAdjSanity.homCorrespondence (Type) _ _ (Fin 2)
    (enrichedCategoryTypeOfCategory (Fin 2))

/-- Agreement with Mathlib: the source's rigidity condition is Mathlib's
`RightRigidCategory C`, i.e. every `X` has `HasRightDual X`, i.e. every `X` has an object `Y`
with an exact pairing (`ExactPairing X Y`: evaluation `Y ⊗ X ⟶ 𝟙_ C` and coevaluation
`𝟙_ C ⟶ X ⊗ Y` satisfying the zigzag identities).
Catalogue: qt-def-rigid-monoidal-category-3. -/
theorem hasRightDual_agreement (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (Nonempty (RightRigidCategory C) ↔ ∀ X : C, Nonempty (HasRightDual X)) ∧
      ∀ X : C, (Nonempty (HasRightDual X) ↔ ∃ Y : C, Nonempty (ExactPairing X Y)) := by
  refine ⟨⟨fun ⟨h⟩ X => ⟨@RightRigidCategory.rightDual C _ _ h X⟩,
    fun h => ⟨@RightRigidCategory.mk C _ _ fun X => (h X).some⟩⟩, fun X => ⟨?_, ?_⟩⟩
  · rintro ⟨h⟩
    exact ⟨@HasRightDual.rightDual C _ _ X h, ⟨@HasRightDual.exact C _ _ X h⟩⟩
  · rintro ⟨Y, ⟨e⟩⟩
    exact ⟨@HasRightDual.mk C _ _ X Y e⟩

end CategoryTheory.CatAdjSanity
