import Canon.Lemmas.DerivedGeometry.FlatDescent.PairModule

/-!
# Extending maps into the module of pairs

If the cone of the value at the initial object is a quasi-isomorphism, a map of a semifree module
to the cones and elements on a simplicial subset of the parameters, along which maps lift against
Kan fibrations, extends to a map into the module of pairs: generator by generator, the value is
first extended and then corrected by a pair that vanishes on the subset.

## Main results

* `DerivedGeometry.ModuleDiagram.exists_pairModule_hom`.
-/

universe u

open CategoryTheory SSet Opposite Simplicial CoherentNerve HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace DerivedGeometry

namespace SemifreeModule

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} (M : SemifreeModule A)

/-- A map sends a combination to the value of a map out of the semifree module that it agrees
with on the terms. -/
theorem hom_extend_eq {N N' : DGModule A} (φ : N ⟶ N') (χ : M.toDGModule ⟶ N')
    (v : M.basis → N.carrier) (x : M.basis →₀ A.carrier)
    (h : ∀ j ∈ x.support, φ.toLinearMap (v j) = χ.toLinearMap (M.gen j).val) :
    φ.toLinearMap (M.extend N v x) = χ.toLinearMap x := by
  rw [M.apply_eq_extend χ x, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    map_finsuppSum]
  exact Finsupp.sum_congr fun j hj => (map_smul φ.toLinearMap _ _).trans (congrArg _ (h j hj))

end SemifreeModule

namespace ModuleDiagram

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P]
  {D : ModuleDiagram k (WithInitial P)} {B B' : SSet.{u}} {ι : B' ⟶ B}

/-- An index on a simplicial subset of the parameters, as an index. -/
abbrev subIndex {U : B.Subcomplex} (i : ConeIndex (⊤ : (nerve P).Subcomplex) (U : SSet.{u})) :
    ConeIndex (⊤ : (nerve P).Subcomplex) B :=
  ⟨i.n, i.σ, i.j, i.d, i.b.1, i.s⟩

/-- A cone that is that of an element at the initial object gives the simplex of cones of it. -/
theorem toMap_app_eq_apexCone {K : SSet.{u}} {e : ℤ}
    (h : ((D.complex.comap WithInitial.incl).obj e).cones (⊤ : (nerve P).Subcomplex) K)
    {d : SimplexCategoryᵒᵖ} (y : K.obj d) (v : ((D.complex.valueComplex .star).X e).obj d)
    (hv : ∀ (n : ℕ) (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (j : Level.{u} n)
      (d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (s : (Chains (apex n) (aboveApex n j)).obj d'),
      h.1 n σ j d' (K.map θ y) s = (D.elements e).act (apexChain σ.1) (apex n) (aboveApex n j)
        d' s (((D.elements e).obj .star).map θ v)) :
    (AbDiagram.coneObj.toMap h).app d y = (D.complex.apexConeMap.f e).app d v := by
  refine Subtype.ext ?_
  funext n σ j d' b s
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective b
  refine Eq.trans (congrArg (fun w => h.1 n σ j d' w s) (?_ :
    (SSet.yonedaEquiv.symm y).app d' (stdSimplex.objEquiv.symm θ) = K.map θ.op y))
      ((hv n σ j d' θ.op s).trans ?_)
  · rfl
  · exact congrArg (fun g : d'.unop ⟶ d.unop => (D.elements e).act (apexChain σ.1) (apex n)
      (aboveApex n j) d' s (((D.elements e).obj .star).map g.op v))
        (Equiv.apply_symm_apply stdSimplex.objEquiv.{u} θ).symm

/-- A simplex of cones of an element at the initial object has the values of the element. -/
theorem ofMap_eq_act {e : ℤ}
    (H : B ⟶ setOf (((D.complex.comap WithInitial.incl).coneComplex ⊤).X e))
    {d : SimplexCategoryᵒᵖ} (x : B.obj d) (v : ((D.complex.valueComplex .star).X e).obj d)
    (h : H.app d x = (D.complex.apexConeMap.f e).app d v) (n : ℕ)
    (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (j : Level.{u} n)
    (s : (Chains (apex n) (aboveApex n j)).obj d) :
    (AbDiagram.coneObj.ofMap H).1 n σ j d x s =
      (D.elements e).act (apexChain σ.1) (apex n) (aboveApex n j) d s v := by
  refine (congrArg (fun z : (((D.complex.comap WithInitial.incl).coneComplex ⊤).X e).obj d =>
    z.1 n σ j d (stdSimplex.objEquiv.symm (𝟙 d.unop)) s) h).trans ?_
  refine congrArg ((D.elements e).act (apexChain σ.1) (apex n) (aboveApex n j) d s) ?_
  change ((D.elements e).obj .star).map
    (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm (𝟙 d.unop))).op v = v
  rw [Equiv.apply_symm_apply, op_id]
  exact ConcreteCategory.congr_hom (((D.elements e).obj .star).map_id d) v

variable {R : DGAlgCat.{u} k} {ψ : D.PairScalars ι R}

/-- Maps into the module of pairs extend from the values on a simplicial subset of the
parameters. -/
theorem exists_pairModule_hom [Algebra ℚ k] [Mono ι] (U : B.Subcomplex)
    (hU : ∀ {K L : SSet.{u}} (p : K ⟶ L) [Fibration p] (g : (U : SSet.{u}) ⟶ K) (τ : B ⟶ L),
      g ≫ p = U.ι ≫ τ → ∃ φ : B ⟶ K, U.ι ≫ φ = g ∧ φ ≫ p = τ)
    (hΦ : IsQuasiIsoAtVertices D.complex.apexConeMap) (M : SemifreeModule R)
    (a : ∀ i : ConeIndex (⊤ : (nerve P).Subcomplex) (U : SSet.{u}), M.toDGModule ⟶
      DGModule.restrictScalars (ψ.cone (subIndex i)) (D.levelObj (indexObj (subIndex i)) i.d))
    (f : ∀ d (x : B'.obj d), ι.app d x ∈ U.obj d →
      (M.toDGModule ⟶ DGModule.restrictScalars (ψ.apex d x) (D.levelObj .star d)))
    (ha : ∀ g, ∃ (h : ((D.complex.comap WithInitial.incl).obj (M.degree g)).cones
        (⊤ : (nerve P).Subcomplex) (U : SSet.{u}))
      (v : ∀ d (x : (U.preimage ι).obj d), ((D.complex.valueComplex .star).X (M.degree g)).obj d),
      (∀ i, (a i).toLinearMap (M.gen g).val = (h.1 i.n i.σ i.j i.d i.b i.s).1) ∧
      (∀ d x (hx : ι.app d x ∈ U.obj d), (f d x hx).toLinearMap (M.gen g).val = (v d ⟨x, hx⟩).1) ∧
      (∀ d d' (θ : d ⟶ d') (x : (U.preimage ι).obj d),
        v d' ((U.preimage ι : SSet.{u}).map θ x) =
          ((D.elements (M.degree g)).obj .star).map θ (v d x)) ∧
      ∀ (n : ℕ) (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (j : Level.{u} n) d
        (x : (U.preimage ι).obj d) (s : (Chains (apex n) (aboveApex n j)).obj d),
        h.1 n σ j d ⟨_, x.2⟩ s =
          (D.elements (M.degree g)).act (apexChain σ.1) (apex n) (aboveApex n j) d s (v d x)) :
    ∃ φ : M.toDGModule ⟶ pairModule ψ,
      (∀ i g, (ψ.evalCone (subIndex i)).toLinearMap (φ.toLinearMap (M.gen g).val) =
        (a i).toLinearMap (M.gen g).val) ∧
      ∀ d x (hx : ι.app d x ∈ U.obj d) g,
        (ψ.evalApex d x).toLinearMap (φ.toLinearMap (M.gen g).val) =
          (f d x hx).toLinearMap (M.gen g).val := by
  let C := D.complex.valueComplex .star
  let C' := (D.complex.comap WithInitial.incl).coneComplex (⊤ : (nerve P).Subcomplex)
  have hC : IsFillable C := D.isFillable_valueComplex .star
  have hC' : IsFillable C' :=
    AbComplex.isFillable_coneComplex fun p => D.isFillable_valueComplex (.of p)
  let Good : M.basis → (pairModule ψ).carrier → Prop := fun g w =>
    (∀ i, (ψ.evalCone (subIndex i)).toLinearMap w = (a i).toLinearMap (M.gen g).val) ∧
      ∀ d x (hx : ι.app d x ∈ U.obj d), (ψ.evalApex d x).toLinearMap w =
        (f d x hx).toLinearMap (M.gen g).val
  obtain ⟨φ, hφ⟩ := M.exists_hom_of_step (P := pairModule ψ) Good (fun g v hv => by
    obtain ⟨h₀, v₀, hh₀, hv₀, hnat, hcomp⟩ := ha g
    let e := M.degree g
    let z := M.extend (pairModule ψ) v (M.differential g)
    have hlow : ∀ l ∈ (M.differential g).support, Good l (v l) := fun l hl =>
      (hv l (M.rank_lt g l (Finsupp.mem_support_iff.1 hl))).2.2
    -- values on the subset extend
    let v' : (U.preimage ι : SSet.{u}) ⟶ setOf (C.X e) :=
      { app := fun d => ↾(v₀ d)
        naturality := fun d d' θ => by ext x; exact hnat d d' θ x }
    obtain ⟨H, f₁, hH, hf₁, hHf⟩ := exists_pair_extension (Φ := D.complex.apexConeMap) ι U hC hC'
      e (AbDiagram.coneObj.toMap h₀) v' fun d x hx => toMap_app_eq_apexCone h₀ ⟨_, hx⟩ _
        fun n σ j d' θ s => by
          refine Eq.trans (congrArg (fun w => h₀.1 n σ j d' w s) (Subtype.ext ?_))
            ((hcomp n σ j d' ((U.preimage ι : SSet.{u}).map θ ⟨x, hx⟩) s).trans (congrArg _
              (hnat d d' θ ⟨x, hx⟩)))
          exact (NatTrans.naturality_apply ι θ x).symm
    let p₁ : D.pairs ι e := ⟨(AbDiagram.coneObj.ofMap H, fun d => f₁.app d),
      fun d d' θ x => NatTrans.naturality_apply f₁ θ x,
      fun n σ j d x s => ofMap_eq_act H (ι.app d x) (f₁.app d x) (hHf d x) n σ j s⟩
    obtain ⟨w₁, hw₁, hval₁⟩ := exists_pairModule_eq ψ p₁
    have hgood₁ : Good g w₁ := by
      refine ⟨fun i => ?_, fun d x hx => ?_⟩
      · have e' : AbDiagram.cones.restrict _ le_rfl U.ι (AbDiagram.coneObj.ofMap H) = h₀ :=
          (AbDiagram.coneObj.ofMap_comp U.ι H).symm.trans
            ((congrArg AbDiagram.coneObj.ofMap hH).trans (AbDiagram.coneObj.ofMap_toMap h₀))
        refine ((hval₁.1 _).trans ?_).trans (hh₀ i).symm
        exact congrArg (fun c => (c.1 i.n i.σ i.j i.d i.b i.s).1) e'
      · refine ((hval₁.2 d x).trans ?_).trans (hv₀ d x hx).symm
        exact congrArg Subtype.val
          (ConcreteCategory.congr_hom (NatTrans.congr_app hf₁ d) ⟨x, hx⟩)
    -- the error is a cycle that vanishes on the subset
    let z' := z - (pairModule ψ).d w₁
    have hzm : z ∈ (pairModule ψ).deg (e - 1) :=
      M.extend_differential_mem v g fun l hl => (hv l hl).1
    have hz' : z' ∈ (pairModule ψ).deg (e - 1) := sub_mem hzm ((pairModule ψ).d_mem hw₁)
    have hdz : (pairModule ψ).d z' = 0 := (map_sub (pairModule ψ).d _ _).trans (by
      rw [show (pairModule ψ).d z = 0 from M.d_extend_differential v g fun l hl => (hv l hl).2.1,
        (pairModule ψ).d_d, sub_zero])
    obtain ⟨q, hq⟩ := exists_pair ψ hz'
    have hqU : ∀ (i : ConeIndex (⊤ : (nerve P).Subcomplex) (U : SSet.{u})),
        q.1.1.1 i.n i.σ i.j i.d i.b.1 i.s = 0 := fun i => Subtype.ext <| by
      refine (hq.1 (subIndex i)).symm.trans ?_
      refine (map_sub (ψ.evalCone (subIndex i)).toLinearMap _ _).trans (sub_eq_zero.2 ?_)
      refine (M.hom_extend_eq (ψ.evalCone (subIndex i)) (a i) v _
        fun l hl => (hlow l hl).1 i).trans ?_
      refine Eq.trans ?_ (((ψ.evalCone (subIndex i)).map_d w₁).trans
        (congrArg (D.levelObj _ i.d).d (hgood₁.1 i))).symm
      rw [← M.d_gen]
      exact (a i).map_d _
    have hqB : ∀ d x, ι.app d x ∈ U.obj d → q.1.2 d x = 0 := fun d x hx => Subtype.ext <| by
      refine (hq.2 d x).symm.trans ?_
      refine (map_sub (ψ.evalApex d x).toLinearMap _ _).trans (sub_eq_zero.2 ?_)
      refine (M.hom_extend_eq (ψ.evalApex d x) (f d x hx) v _
        fun l hl => (hlow l hl).2 d x hx).trans ?_
      refine Eq.trans ?_ (((ψ.evalApex d x).map_d w₁).trans
        (congrArg (D.levelObj .star d).d (hgood₁.2 d x hx))).symm
      rw [← M.d_gen]
      exact (f d x hx).map_d _
    have hqd (i) : (D.levelObj (indexObj i) i.d).d (q.1.1.1 i.n i.σ i.j i.d i.b i.s).1 = 0 :=
      (congrArg (D.levelObj (indexObj i) i.d).d (hq.1 i)).symm.trans
        (((ψ.evalCone i).map_d z').symm.trans ((congrArg _ hdz).trans (map_zero _)))
    have hqd' (d x) : (D.levelObj .star d).d (q.1.2 d x).1 = 0 :=
      (congrArg (D.levelObj .star d).d (hq.2 d x)).symm.trans
        (((ψ.evalApex d x).map_d z').symm.trans ((congrArg _ hdz).trans (map_zero _)))
    have hshape : ∀ {p : WithInitial P} {d : SimplexCategoryᵒᵖ}
        (y : ((D.elements (e - 1)).obj p).obj d) e'', (D.levelObj p d).d y.1 = 0 →
        ((D.differential (e - 1) e'').app p).app d y = 0 := fun {p d} y e'' hy => by
      by_cases he : e'' + 1 = e - 1
      · exact Subtype.ext (((D.tuple p).degreeD_apply he y).trans hy)
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app ((D.tuple p).degreeD_of_ne (j := D.position p) he) d) y
    let q' : B' ⟶ setOf (C.X (e - 1)) :=
      { app := fun d => ↾(q.1.2 d)
        naturality := fun d d' θ => by ext x; exact q.2.1 d d' θ x }
    obtain ⟨H₂, f₂, hdH₂, hdf₂, hH₂U, hf₂U, hH₂f⟩ := exists_pair_primitive
      (Φ := D.complex.apexConeMap) ι U hC hC' hΦ hU (sub_add_cancel e 1)
      (AbDiagram.coneObj.toMap q.1.1) q'
      (fun d x e'' => Subtype.ext (funext fun n => funext fun σ => funext fun j => funext fun d' =>
        funext fun b => funext fun s => hshape _ e'' (hqd ⟨n, σ, j, d', _, s⟩)))
      (fun d x e'' => hshape _ e'' (hqd' d x))
      (fun d x => by
        refine Subtype.ext ?_
        funext n σ j d' b s
        obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective b
        exact hqU ⟨n, σ, j, d', (U : SSet.{u}).map θ.op x, s⟩)
      (fun d x hx => hqB d x hx)
      (fun d x => toMap_app_eq_apexCone q.1.1 (ι.app d x) _ fun n σ j d' θ s =>
        (congrArg (fun w => q.1.1.1 n σ j d' w s) (NatTrans.naturality_apply ι θ x).symm).trans
          ((q.2.2 n σ j d' (B'.map θ x) s).trans (congrArg _ (q.2.1 d d' θ x))))
    let p₂ : D.pairs ι e := ⟨(AbDiagram.coneObj.ofMap H₂, fun d => f₂.app d),
      fun d d' θ x => NatTrans.naturality_apply f₂ θ x,
      fun n σ j d x s => ofMap_eq_act H₂ (ι.app d x) (f₂.app d x) (hH₂f d x) n σ j s⟩
    obtain ⟨w₂, hw₂, hval₂⟩ := exists_pairModule_eq ψ p₂
    refine ⟨w₁ + w₂, add_mem hw₁ hw₂, ?_, fun i => ?_, fun d x hx => ?_⟩
    · rw [map_add]
      refine (congrArg ((pairModule ψ).d w₁ + ·) (?_ : (pairModule ψ).d w₂ = z')).trans
        (add_sub_cancel _ _)
      refine pairModule_ext ψ (fun i => ?_) fun d x => ?_
      · refine ((ψ.evalCone i).map_d w₂).trans
          ((congrArg (D.levelObj (indexObj i) i.d).d (hval₂.1 i)).trans (Eq.trans ?_ (hq.1 i).symm))
        have h₂ := congrArg (fun w : (C'.X (e - 1)).obj i.d =>
          w.1 i.n i.σ i.j i.d (stdSimplex.objEquiv.symm (𝟙 i.d.unop)) i.s) (hdH₂ i.d i.b)
        refine ((D.tuple _).degreeD_apply (sub_add_cancel e 1) _).symm.trans
          (congrArg Subtype.val (h₂.trans ?_))
        exact congrArg (fun c => c.1 i.n i.σ i.j i.d i.b i.s)
          (AbDiagram.coneObj.ofMap_toMap q.1.1)
      · refine ((ψ.evalApex d x).map_d w₂).trans
          ((congrArg (D.levelObj .star d).d (hval₂.2 d x)).trans (Eq.trans ?_ (hq.2 d x).symm))
        exact ((D.tuple _).degreeD_apply (sub_add_cancel e 1) _).symm.trans
          (congrArg Subtype.val (hdf₂ d x))
    · refine ((map_add (ψ.evalCone _).toLinearMap _ _).trans
        (congrArg₂ (· + ·) (hgood₁.1 i) ?_)).trans (add_zero _)
      refine (hval₂.1 _).trans ?_
      exact congrArg (fun w : (C'.X e).obj i.d =>
        (w.1 i.n i.σ i.j i.d (stdSimplex.objEquiv.symm (𝟙 i.d.unop)) i.s).1) (hH₂U i.d i.b)
    · refine ((map_add (ψ.evalApex d x).toLinearMap _ _).trans
        (congrArg₂ (· + ·) (hgood₁.2 d x hx) ?_)).trans (add_zero _)
      exact (hval₂.2 d x).trans (congrArg Subtype.val (hf₂U d x hx)))
  exact ⟨φ, fun i g => (hφ g).1 i, fun d x hx g => (hφ g).2 d x hx⟩

end ModuleDiagram

end DerivedGeometry
