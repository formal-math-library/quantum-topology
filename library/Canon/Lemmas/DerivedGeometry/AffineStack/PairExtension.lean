import Canon.Lemmas.DerivedGeometry.AffineStack.PairFamily
import Canon.Lemmas.DerivedGeometry.FlatDescent.PairHom

/-!
# Extending compatible maps out of a semifree algebra

Let a coherent diagram of semifree algebras have a quasi-isomorphism as the cone of its elements
at the initial object.  Compatible maps out of a semifree algebra into the algebras at the
indices on a simplicial subset of the parameters, along which maps lift against Kan fibrations,
extend to all indices: generator by generator, by induction on the degree, the values are first
extended and then corrected by a pair that vanishes on the subset.

## Main results

* `DerivedGeometry.unitDiagram.exists_pairScalars_extension`
-/

universe u

open CategoryTheory SSet Opposite Simplicial CoherentNerve HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace DerivedGeometry.unitDiagram

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u + 1} Q]
  {c : nerve Q ⟶ DGAlgebra k} {P : Type u} [Category.{u} P] {w : WithInitial P ⥤ Q}
  {B B' : SSet.{u}} {ι : B' ⟶ B} {R : CommDGAlgCat.{u} k}

/-- A cycle of an algebra is killed by every differential of its elements. -/
theorem differential_eq_zero {p : WithInitial P} {d : SimplexCategoryᵒᵖ} {e e' : ℤ}
    (v : (((unitDiagram c w).elements e).obj p).obj d)
    (hv : (level c w p d).obj.d (coefficient d v) = 0) :
    (((unitDiagram c w).differential e e').app p).app d v = 0 := by
  by_cases h : e' + 1 = e
  · exact coefficient_injective ((coefficient_differential h v).trans
      (hv.trans (map_zero (coefficient d)).symm))
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (((unitDiagram c w).tuple p).degreeD_of_ne h) d) v

variable {U : B.Subcomplex} (G : FreeGenerators R)
  (ψ₀ : (unitDiagram c w).PairScalars (Subcomplex.fromPreimage U ι) R.obj)

/-- A pair has on the subset the values of the maps at a generator. -/
def RestrictsTo (g : G.Index) (p : (unitDiagram c w).pairs ι (G.degree g : ℤ)) : Prop :=
  (∀ i, value p (Sum.inl (ModuleDiagram.subIndex i)) = (ψ₀.cone i).toAlgHom (G.gen g)) ∧
    ∀ d (x : (U.preimage ι).obj d),
      value p (Sum.inr ⟨d, x.1⟩) = (ψ₀.apex d x).toAlgHom (G.gen g)

variable [Algebra ℚ k]

variable [Mono ι]

/-- The values on the subset extend. -/
theorem exists_restrictsTo (g : G.Index) :
    ∃ p : (unitDiagram c w).pairs ι (G.degree g : ℤ), RestrictsTo G ψ₀ g p := by
  let D := unitDiagram c w
  obtain ⟨q, hq⟩ := exists_value_eq (IsPairFamily.of_pairScalars ψ₀ (G.gen_mem g))
  let h₀ : ((D.complex.comap WithInitial.incl).obj (G.degree g : ℤ)).cones
      (⊤ : (nerve P).Subcomplex) (U : SSet.{u}) := q.1.1
  let v : (U.preimage ι : SSet.{u}) ⟶ setOf ((D.complex.valueComplex .star).X (G.degree g : ℤ)) :=
    { app := fun d => ↾(q.1.2 d)
      naturality := fun d d' θ => by ext x; exact q.2.1 d d' θ x }
  have ha : ∀ i : ModuleDiagram.ConeIndex (⊤ : (nerve P).Subcomplex) (U : SSet.{u}),
      coefficient (c := c) (w := w) (p := ModuleDiagram.indexObj i)
        i.d (h₀.1 i.n i.σ i.j i.d i.b i.s) = (ψ₀.cone i).toAlgHom (G.gen g) :=
    fun i => hq (Sum.inl i)
  have hb : ∀ d x, coefficient (c := c) (w := w) (p := WithInitial.star) d (v.app d x) = (ψ₀.apex d x).toAlgHom (G.gen g) :=
    fun d x => hq (Sum.inr ⟨d, x⟩)
  have hc := q.2.2
  obtain ⟨H, f, hH, hf, hHf⟩ := exists_pair_extension (Φ := D.complex.apexConeMap) ι U
    (D.isFillable_valueComplex .star)
    (AbComplex.isFillable_coneComplex fun p => D.isFillable_valueComplex (.of p)) _
    (AbDiagram.coneObj.toMap h₀) v fun d x hx =>
      ModuleDiagram.toMap_app_eq_apexCone h₀ ⟨_, hx⟩ _ fun n σ j d' θ s => by
        refine (Eq.trans (congrArg (fun z => h₀.1 n σ j d' z s) (Subtype.ext ?_))
          (hc n σ j d' ((U.preimage ι : SSet.{u}).map θ ⟨x, hx⟩) s)).trans
            (congrArg _ (NatTrans.naturality_apply v θ ⟨x, hx⟩))
        exact (NatTrans.naturality_apply ι θ x).symm
  refine ⟨⟨(AbDiagram.coneObj.ofMap H, fun d => f.app d),
    fun d d' θ x => NatTrans.naturality_apply f θ x,
    fun n σ j d x s => ModuleDiagram.ofMap_eq_act H (ι.app d x) (f.app d x) (hHf d x) n σ j s⟩,
    fun i => ?_, fun d x => ?_⟩
  · have e : AbDiagram.cones.restrict _ le_rfl U.ι (AbDiagram.coneObj.ofMap H) = h₀ :=
      (AbDiagram.coneObj.ofMap_comp U.ι H).symm.trans
        ((congrArg AbDiagram.coneObj.ofMap hH).trans (AbDiagram.coneObj.ofMap_toMap h₀))
    exact (congrArg (fun z : ((D.complex.comap WithInitial.incl).obj (G.degree g : ℤ)).cones
        (⊤ : (nerve P).Subcomplex) (U : SSet.{u}) =>
      coefficient (c := c) (w := w) (p := ModuleDiagram.indexObj i)
        i.d (z.1 i.n i.σ i.j i.d i.b i.s)) e).trans (ha i)
  · exact (congrArg (coefficient (c := c) (w := w) (p := WithInitial.star) d)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hf d) x)).trans (hb d x)

variable (hU : ∀ {K L : SSet.{u}} (p : K ⟶ L) [Fibration p] (g : (U : SSet.{u}) ⟶ K) (τ : B ⟶ L),
    g ≫ p = U.ι ≫ τ → ∃ φ : B ⟶ K, U.ι ≫ φ = g ∧ φ ≫ p = τ)
  (hΦ : IsQuasiIsoAtVertices (unitDiagram c w).complex.apexConeMap)

include hU hΦ in
/-- A cycle that vanishes on the subset is the differential of a pair that vanishes there. -/
theorem exists_value_d_eq {e : ℤ} (q : (unitDiagram c w).pairs ι (e - 1))
    (hqd : ∀ i, (pairLevel c w i).obj.d (value q i) = 0)
    (hqU : ∀ i : ModuleDiagram.ConeIndex (⊤ : (nerve P).Subcomplex) (U : SSet.{u}),
      value q (Sum.inl (ModuleDiagram.subIndex i)) = 0)
    (hqB : ∀ d (x : (U.preimage ι).obj d), value q (Sum.inr ⟨d, x.1⟩) = 0) :
    ∃ p : (unitDiagram c w).pairs ι e,
      (∀ i : ModuleDiagram.ConeIndex (⊤ : (nerve P).Subcomplex) (U : SSet.{u}),
        value p (Sum.inl (ModuleDiagram.subIndex i)) = 0) ∧
      (∀ d (x : (U.preimage ι).obj d), value p (Sum.inr ⟨d, x.1⟩) = 0) ∧
      ∀ i, (pairLevel c w i).obj.d (value p i) = value q i := by
  let D := unitDiagram c w
  let q' : B' ⟶ setOf ((D.complex.valueComplex .star).X (e - 1)) :=
    { app := fun d => ↾(q.1.2 d)
      naturality := fun d d' θ => by ext x; exact q.2.1 d d' θ x }
  obtain ⟨H, f, hdH, hdf, hHU, hfU, hHf⟩ := exists_pair_primitive
    (Φ := D.complex.apexConeMap) ι U (D.isFillable_valueComplex .star)
    (AbComplex.isFillable_coneComplex fun p => D.isFillable_valueComplex (.of p)) hΦ hU
    (sub_add_cancel e 1) (AbDiagram.coneObj.toMap q.1.1) q'
    (fun d x e'' => Subtype.ext (funext fun n => funext fun σ => funext fun j =>
      funext fun d' => funext fun b => funext fun s =>
        differential_eq_zero (c := c) (w := w)
          (p := .of ((σ.1 : ComposableArrows P n).obj j.down)) _ (hqd (Sum.inl ⟨n, σ, j, d', _, s⟩))))
    (fun d x e'' => differential_eq_zero (c := c) (w := w) (p := WithInitial.star) _ (hqd (Sum.inr ⟨d, x⟩)))
    (fun d x => by
      refine Subtype.ext ?_
      funext n σ j d' b s
      obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective b
      exact coefficient_injective (c := c) (w := w)
        (p := .of ((σ.1 : ComposableArrows P n).obj j.down)) ((hqU ⟨n, σ, j, d', (U : SSet.{u}).map θ.op x, s⟩).trans
        (map_zero _).symm))
    (fun d x hx => coefficient_injective (c := c) (w := w) (p := WithInitial.star)
      ((hqB d ⟨x, hx⟩).trans (map_zero _).symm))
    (fun d x => ModuleDiagram.toMap_app_eq_apexCone q.1.1 (ι.app d x) _ fun n σ j d' θ s =>
      (congrArg (fun z => q.1.1.1 n σ j d' z s) (NatTrans.naturality_apply ι θ x).symm).trans
        ((q.2.2 n σ j d' (B'.map θ x) s).trans (congrArg _ (q.2.1 d d' θ x))))
  refine ⟨⟨(AbDiagram.coneObj.ofMap H, fun d => f.app d),
    fun d d' θ x => NatTrans.naturality_apply f θ x,
    fun n σ j d x s => ModuleDiagram.ofMap_eq_act H (ι.app d x) (f.app d x) (hHf d x) n σ j s⟩,
    fun i => ?_, fun d x => ?_, fun i => ?_⟩
  · refine Eq.trans (congrArg (fun z :
      (((D.complex.comap WithInitial.incl).coneComplex ⊤).X e).obj i.d =>
      coefficient (c := c) (w := w) (p := ModuleDiagram.indexObj i) i.d
        (z.1 i.n i.σ i.j i.d (stdSimplex.objEquiv.symm (𝟙 i.d.unop)) i.s)) (hHU i.d i.b)) ?_
    exact map_zero (coefficient (c := c) (w := w) (p := ModuleDiagram.indexObj i) i.d)
  · exact (congrArg (coefficient (c := c) (w := w) (p := WithInitial.star) d) (hfU d x.1 x.2)).trans (map_zero _)
  · rcases i with i | ⟨d, x⟩
    · refine (coefficient_differential (c := c) (w := w) (p := ModuleDiagram.indexObj i)
        (sub_add_cancel e 1) _).symm.trans (congrArg (coefficient (c := c) (w := w) (p := ModuleDiagram.indexObj i) i.d) ?_)
      refine (congrArg (fun z :
        (((D.complex.comap WithInitial.incl).coneComplex ⊤).X (e - 1)).obj i.d =>
          z.1 i.n i.σ i.j i.d (stdSimplex.objEquiv.symm (𝟙 i.d.unop)) i.s) (hdH i.d i.b)).trans ?_
      exact congrArg (fun z => z.1 i.n i.σ i.j i.d i.b i.s)
        (AbDiagram.coneObj.ofMap_toMap q.1.1)
    · exact (coefficient_differential (c := c) (w := w) (p := WithInitial.star) (sub_add_cancel e 1) _).symm.trans
        (congrArg (coefficient (c := c) (w := w) (p := WithInitial.star) d) (hdf d x))

/-- Values on generators that commute with the differential below a degree. -/
def IsGoodBelow (N : ℕ) (y : ∀ g, (unitDiagram c w).pairs ι (G.degree g : ℤ)) : Prop :=
  (∀ g, RestrictsTo G ψ₀ g (y g)) ∧
    ∀ g, G.degree g < N → ∀ i, (pairLevel c w i).obj.d (value (y g) i) =
      G.extend (fun g' => value (y g') i) (R.obj.d (G.gen g))

include hU hΦ in
/-- The values are corrected one degree at a time. -/
theorem exists_isGoodBelow_succ (N : ℕ) (y : ∀ g, (unitDiagram c w).pairs ι (G.degree g : ℤ))
    (h : IsGoodBelow G ψ₀ N y) :
    ∃ y', IsGoodBelow G ψ₀ (N + 1) y' ∧ ∀ g, G.degree g < N → y' g = y g := by
  classical
  obtain ⟨hy, hd⟩ := h
  have hmem : ∀ i g, value (y g) i ∈ (pairLevel c w i).obj.deg (G.degree g : ℤ) :=
    fun i g => (isPairFamily_value (y g)).mem i
  have key : ∀ g, G.degree g = N → ∃ p : (unitDiagram c w).pairs ι (G.degree g : ℤ),
      (∀ i : ModuleDiagram.ConeIndex (⊤ : (nerve P).Subcomplex) (U : SSet.{u}),
        value p (Sum.inl (ModuleDiagram.subIndex i)) = 0) ∧
      (∀ d (x : (U.preimage ι).obj d), value p (Sum.inr ⟨d, x.1⟩) = 0) ∧
      ∀ i, (pairLevel c w i).obj.d (value p i) =
        G.extend (fun g' => value (y g') i) (R.obj.d (G.gen g)) -
          (pairLevel c w i).obj.d (value (y g) i) := by
    intro g hg
    have hdx : R.obj.d (G.gen g) ∈ R.obj.deg ((G.degree g : ℤ) - 1) :=
      R.obj.d_mem (G.gen_mem g)
    obtain ⟨q, hq⟩ := exists_value_eq
      ((IsPairFamily.extend G (fun g' => isPairFamily_value (y g')) hdx).sub
        (isPairFamily_value (y g)).diff)
    obtain ⟨p, h₁, h₂, h₃⟩ := exists_value_d_eq hU hΦ q
      (fun i => by
        rw [hq i, map_sub, DGAlgCat.d_d, sub_zero,
          ← G.extend_d (hmem i) (fun l hl => hd l (by omega) i) hdx, R.obj.d_d, map_zero])
      (fun i => by
        let f : R ⟶ pairLevel (B' := B') c w (Sum.inl (ModuleDiagram.subIndex i)) :=
          ObjectProperty.homMk (ψ₀.cone i)
        rw [hq, sub_eq_zero, funext fun g' => (hy g').1 i, (hy g).1 i]
        exact (G.extend_eq_hom f _).trans (f.hom.map_d _))
      (fun d x => by
        let f : R ⟶ pairLevel (B := B) c w (Sum.inr ⟨d, x.1⟩) :=
          ObjectProperty.homMk (ψ₀.apex d x)
        rw [hq, sub_eq_zero, funext fun g' => (hy g').2 d x, (hy g).2 d x]
        exact (G.extend_eq_hom f _).trans (f.hom.map_d _))
    exact ⟨p, h₁, h₂, fun i => (h₃ i).trans (hq i)⟩
  choose p hpU hpB hpd using key
  let y' : ∀ g, (unitDiagram c w).pairs ι (G.degree g : ℤ) := fun g =>
    if h : G.degree g = N then y g + p g h else y g
  have hy' : ∀ i g, value (y' g) i ∈ (pairLevel c w i).obj.deg (G.degree g : ℤ) :=
    fun i g => (isPairFamily_value (y' g)).mem i
  refine ⟨y', ⟨fun g => ?_, fun g hg i => ?_⟩, fun g hg => dif_neg (by omega)⟩
  · by_cases h : G.degree g = N
    · rw [show y' g = y g + p g h from dif_pos h]
      refine ⟨fun i => ?_, fun d x => ?_⟩
      · rw [value_add, hpU g h i, add_zero, (hy g).1 i]
      · rw [value_add, hpB g h d x, add_zero, (hy g).2 d x]
    · rw [show y' g = y g from dif_neg h]
      exact hy g
  · rw [G.extend_congr (hy' i) (hmem i)
      (fun l hl => congrArg (fun z => value z i) (dif_neg (by omega)))
      (R.obj.d_mem (G.gen_mem g))]
    by_cases h : G.degree g = N
    · rw [show y' g = y g + p g h from dif_pos h, value_add, map_add, hpd g h i,
        add_sub_cancel]
    · rw [show y' g = y g from dif_neg h]
      exact hd g (by omega) i

include hU hΦ in
/-- Values on the generators commute with the differential. -/
theorem exists_values :
    ∃ y : ∀ g, (unitDiagram c w).pairs ι (G.degree g : ℤ), (∀ g, RestrictsTo G ψ₀ g (y g)) ∧
      ∀ i g, (pairLevel c w i).obj.d (value (y g) i) =
        G.extend (fun g' => value (y g') i) (R.obj.d (G.gen g)) := by
  choose y₀ hy₀ using exists_restrictsTo G ψ₀
  choose next hnext hstable using exists_isGoodBelow_succ G ψ₀ hU hΦ
  let seq : ∀ N, {y // IsGoodBelow G ψ₀ N y} := fun N => Nat.rec
    (motive := fun N => {y // IsGoodBelow G ψ₀ N y})
    ⟨y₀, hy₀, fun g hg => absurd hg (Nat.not_lt_zero _)⟩
    (fun N y => ⟨next N y.1 y.2, hnext N y.1 y.2⟩) N
  have stable : ∀ g M, G.degree g < M → (seq M).1 g = (seq (G.degree g + 1)).1 g := by
    intro g M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih => exact (hstable M (seq M).1 (seq M).2 g hM).trans ih
  refine ⟨fun g => (seq (G.degree g + 1)).1 g, fun g => (seq _).2.1 g, fun i g => ?_⟩
  rw [G.extend_congr (fun l => (isPairFamily_value ((seq (G.degree l + 1)).1 l)).mem i)
    (fun l => (isPairFamily_value ((seq (G.degree g + 1)).1 l)).mem i)
    (fun l hl => congrArg (fun z => value z i)
      (stable l (G.degree g + 1) (by omega)).symm) (R.obj.d_mem (G.gen_mem g))]
  exact (seq (G.degree g + 1)).2.2 g (Nat.lt_succ_self _) i

include hU hΦ in
/-- Compatible maps out of a semifree algebra extend from a simplicial subset of the
parameters. -/
theorem exists_pairScalars_extension (hR : IsSemifree R) :
    ∃ ψ : (unitDiagram c w).PairScalars ι R.obj,
      (∀ i, ψ.cone (ModuleDiagram.subIndex i) = ψ₀.cone i) ∧
        ∀ d (x : (U.preimage ι).obj d), ψ.apex d x.1 = ψ₀.apex d x := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  obtain ⟨y, hy, hd⟩ := exists_values G ψ₀ hU hΦ
  let F : ∀ i, R ⟶ pairLevel c w i := fun i =>
    G.lift (fun g => (isPairFamily_value (y g)).mem i) (hd i)
  have hF : ∀ i g, (F i).hom.toAlgHom (G.gen g) = value (y g) i := fun i g =>
    G.extend_gen (fun g => (isPairFamily_value (y g)).mem i) g
  obtain ⟨ψ, h₁, h₂⟩ := exists_pairScalars_of_gen (ι := ι) G F fun g => by
    rw [funext fun i => hF i g]
    exact isPairFamily_value (y g)
  refine ⟨ψ, fun i => ?_, fun d x => ?_⟩
  · rw [h₁]
    exact congrArg InducedCategory.Hom.hom
      (G.hom_ext (f' := ObjectProperty.homMk (ψ₀.cone i)) fun g =>
        (hF _ g).trans ((hy g).1 i))
  · rw [h₂]
    exact congrArg InducedCategory.Hom.hom
      (G.hom_ext (f' := ObjectProperty.homMk (ψ₀.apex d x)) fun g =>
        (hF _ g).trans ((hy g).2 d x))

end DerivedGeometry.unitDiagram
