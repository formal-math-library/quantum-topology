import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.AlgebraicTopology.SimplicialCategory.FreeAdjunction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Lifting

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval Topology
open CategoryTheory.NFoldSimplicialObject

namespace LurieSanity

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

/-- A map between one-point spaces is a weak homotopy equivalence. -/
theorem weq_of_subsingleton {A B : DeltaGenerated.{0}} (f : A ⟶ B) (hA : ∀ a b : A, a = b)
    (hB : ∀ a b : B, a = b) (a : A) : DeltaGenerated.weakHomotopyEquivalences f :=
  weq_of_bijective f (fun a b _ => hB a b) ⟨fun x y _ => hA x y, fun _ => ⟨a, hB _ _⟩⟩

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
    fun _ => ⟨(congrArg Prod.fst h₁).trans (congrArg Prod.fst h₃).symm,
      (congrArg Prod.snd h₁).trans (congrArg Prod.fst h₂).symm,
      (congrArg Prod.snd h₂).trans (congrArg Prod.snd h₃).symm⟩, rfl, rfl, rfl⟩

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
  have hx : (X.δ 1 (X.σ 0 x), X.δ 0 (X.σ 0 x)) = (x, x) := Prod.ext h₁ h₀
  have ha : X.IsClassOf (X.σ 0 x) (cls X _ hx) := ⟨hx, rfl⟩
  have hc : X.Composes (cls X _ hx) (cls X _ hx) (cls X _ hx) :=
    composes_of_faces X _ (by rw [k₂]; exact ha) (by rw [k₀]; exact ha) (by rw [k₁]; exact ha)
  exact ⟨x, x, _, _, _, _, ha, ha, ha, hc, hc⟩

/-- The one-point space. -/
abbrev pt : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The constant n-fold simplicial space at a point. -/
abbrev ptN (n : ℕ) : NFoldSimplicialObject n DeltaGenerated.{0} := (Functor.const _).obj pt

/-- The point is an (∞,n)-category. -/
theorem isCompleteSegalSpace_ptN (n : ℕ) : NFoldSimplicialObject.IsCompleteSegalSpace (ptN n) := by
  unfold NFoldSimplicialObject.IsCompleteSegalSpace NFoldSimplicialObject.IsSegalSpace
  refine ⟨⟨fun p k m => ?_, fun p k k' => ?_⟩, fun p k => ⟨fun x => ?_, ?_⟩⟩
  · exact weq_of_subsingleton _ (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
      (fun a b => Subtype.ext (Prod.ext (funext fun _ => Subsingleton.elim (α := PUnit) _ _)
        (funext fun _ => ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)))
      PUnit.unit
  · exact weq_id pt
  · exact isInvertible_σ _ x
  · exact weq_of_subsingleton _ (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
      (fun a b => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)) PUnit.unit

/-- The point as an (∞,n)-category. -/
abbrev ptCat (n : ℕ) : InftyNCategory.{0} n := ⟨ptN n, isCompleteSegalSpace_ptN n⟩

/-- `Hom_Y(a, b)_k` has at most one point when every level of `Y` does. -/
theorem homSpace_eq_of_subsingleton {M : ℕ} (Y : NFoldSimplicialObject (M + 1) DeltaGenerated.{0})
    (a b : Y.obj fun _ => op ⦋0⦌) (k : Fin M → SimplexCategoryᵒᵖ)
    (h : ∀ t (u v : Y.obj t), u = v) (p q : homSpace Y a b k) : p = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => h _ _ _)
    (Prod.ext (h _ _ _) (ContinuousMap.ext fun _ => h _ _ _)))

/-- A space in which every path is constant has trivial `πₖ₊₁` at every point. -/
theorem subsingleton_pi {Y : Type} [TopologicalSpace Y] (hY : ∀ a b : Y, Joined a b → a = b)
    (k : ℕ) (y : Y) : Subsingleton (π_ (k + 1) Y y) := by
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  have hc : ∀ (p : GenLoop (Fin (k + 1)) Y y) (c : I^(Fin (k + 1))), p c = y := fun p c =>
    (hY _ _ ((PathConnectedSpace.joined c (fun _ => 0)).map p.1.continuous)).trans
      (p.2 _ ⟨0, Or.inl rfl⟩)
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn' with | h p => ?_
  induction b using Quotient.inductionOn' with | h q => ?_
  rw [show p = q from Subtype.ext (ContinuousMap.ext fun c => (hc p c).trans (hc q c).symm)]

/-- The discrete space on two points. -/
abbrev boolSp : DeltaGenerated.{0} := TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Bool)

/-- The circle `ℝ/ℤ` is Delta-generated (a quotient of `ℝ¹`). -/
instance : DeltaGeneratedSpace (AddCircle (1 : ℝ)) :=
  haveI : IsGeneratedBy (fun n : ℕ => Fin n → ℝ) (Fin 1 → ℝ) :=
    inferInstanceAs (IsGeneratedBy (fun n : ℕ => Fin n → ℝ) ((fun n : ℕ => Fin n → ℝ) 1))
  haveI : DeltaGeneratedSpace ℝ := (Homeomorph.funUnique (Fin 1) ℝ).isQuotientMap.isGeneratedBy
  (QuotientAddGroup.isQuotientMap_mk _).isGeneratedBy

/-- The circle `ℝ/ℤ`. -/
abbrev circleSp : DeltaGenerated.{0} := DeltaGenerated.of (AddCircle (1 : ℝ))

/-- The loop `t ↦ [t]` around the circle is not null-homotopic (`π₁(S¹) ≠ 0`): its lift
to `ℝ` from `0` ends at `1`, the lift of the constant loop at `0`. -/
theorem not_subsingleton_pi_one_circle : ¬ Subsingleton (π_ 1 (AddCircle (1 : ℝ)) 0) := by
  intro hs
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  let ℓ : GenLoop (Fin 1) (AddCircle (1 : ℝ)) 0 :=
    ⟨⟨fun c => (((c 0 : I) : ℝ) : AddCircle (1 : ℝ)),
      cov.continuous.comp (continuous_subtype_val.comp (continuous_apply 0))⟩, by
      rintro y ⟨i, hi | hi⟩ <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
        simp [hi, AddCircle.coe_period]⟩
  obtain ⟨H⟩ := Quotient.exact (hs.elim (Quotient.mk' ℓ) (Quotient.mk' GenLoop.const))
  let γ₀ : C(I, AddCircle (1 : ℝ)) :=
    ⟨fun t => ((t : ℝ) : AddCircle (1 : ℝ)), cov.continuous.comp continuous_subtype_val⟩
  have hrel : γ₀.HomotopicRel (ContinuousMap.const I 0) {0, 1} :=
    ⟨{ toFun := fun tx => H (tx.fst, fun _ => tx.snd)
       map_zero_left := fun _ => H.apply_zero _
       map_one_left := fun _ => H.apply_one _
       prop' := fun t y iH => H.prop' _ _ ⟨0, iH⟩ }⟩
  have hlift : ∀ {γ : C(I, AddCircle (1 : ℝ))} {g : I → ℝ} (hg : Continuous g)
      (hγ : ∀ t, γ t = g t) (h0 : γ 0 = ((0 : ℝ) : AddCircle (1 : ℝ))) (hg0 : g 0 = 0),
      cov.liftPath γ 0 h0 1 = g 1 := fun {γ} {g} hg hγ h0 hg0 =>
    congrFun (cov.eq_of_comp_eq (cov.liftPath γ 0 h0).continuous hg
      (by rw [cov.liftPath_lifts]; funext t; exact hγ t) 0
      ((cov.liftPath_zero γ 0 h0).trans hg0.symm)) 1
  have h₀ : γ₀ 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp [γ₀]
  have h₁ : (ContinuousMap.const I (0 : AddCircle (1 : ℝ))) 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simp
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel 0 h₀ h₁
  rw [hlift (g := fun t : I => (t : ℝ)) continuous_subtype_val (fun _ => rfl) h₀ rfl,
    hlift (g := fun _ : I => (0 : ℝ)) continuous_const (fun _ => by simp) h₁ rfl] at key
  exact one_ne_zero key

/-- For `n = 1` every slice functor is the identity coordinate. -/
theorem pi'_one (p : Fin 1) (k : Fin 1 → SimplexCategoryᵒᵖ) :
    (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) :
      SimplexCategoryᵒᵖ ⥤ (Fin 1 → SimplexCategoryᵒᵖ)) = Functor.pi' (fun _ => 𝟭 _) := by
  congr 1
  funext j
  rw [if_pos (Subsingleton.elim j p)]

/-- For `n = 1` the globularity condition holds (the 0-fold space `X_0`). -/
theorem glob_one (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) (p : Fin 1)
    (k : Fin 1 → SimplexCategoryᵒᵖ) : ∀ l, DeltaGenerated.weakHomotopyEquivalences
      ((Functor.pi' (fun j => if j < p then (Functor.const _).obj (k j) else if j = p then
        (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) ⋙ X).map
        (fun j => (const (l j).unop ⦋0⦌ 0).op : (fun _ => op ⦋0⦌) ⟶ l)) := by
  have hG : (fun j : Fin 1 => if j < p then (Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj (k j)
      else if j = p then (Functor.const _).obj (op ⦋0⦌)
      else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) = fun _ => (Functor.const _).obj (op ⦋0⦌) := by
    funext j
    rw [if_neg (by rw [Subsingleton.elim j p]; exact lt_irrefl p), if_pos (Subsingleton.elim j p)]
  rw [hG]
  intro k'
  show DeltaGenerated.weakHomotopyEquivalences (X.map (𝟙 (fun _ => op ⦋0⦌)))
  rw [X.map_id]
  exact weq_id _

/-- A 1-fold simplicial space is a 1-fold Segal space iff it is a Segal space. -/
theorem isSegalSpace_one_iff (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    NFoldSimplicialObject.IsSegalSpace X ↔ SimplicialObject.IsSegalSpace
      (Functor.pi' (fun _ => 𝟭 _) ⋙ X ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  unfold NFoldSimplicialObject.IsSegalSpace
  simp only [pi'_one]
  exact ⟨fun h => h.1 0 (fun _ => op ⦋0⦌), fun h => ⟨fun _ _ => h, glob_one X⟩⟩

/-- For `n = 1` complete 1-fold Segal spaces are complete Segal spaces. -/
theorem isCompleteSegalSpace_one_iff (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    NFoldSimplicialObject.IsCompleteSegalSpace X ↔ SimplicialObject.IsCompleteSegalSpace
      (Functor.pi' (fun _ => 𝟭 _) ⋙ X ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  unfold NFoldSimplicialObject.IsCompleteSegalSpace SimplicialObject.IsCompleteSegalSpace
  rw [isSegalSpace_one_iff]
  simp only [pi'_one]
  exact ⟨fun h => ⟨h.1, h.2 0 (fun _ => op ⦋0⦌)⟩, fun h => ⟨h.1, fun _ _ => h.2⟩⟩

/-- The nerve of `[1] = {0 < 1}`. -/
abbrev intervalSS : SimplexCategoryᵒᵖ ⥤ Type :=
  { obj := fun k => Fin (k.unop.len + 1) →o Fin 2
    map := fun f => TypeCat.ofHom fun v => v.comp f.unop.toOrderHom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The discrete nerve of `[1]` as a 1-fold simplicial space. -/
abbrev nerveOne : NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ intervalSS ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- `nerveOne` read as a simplicial space in `TopCat`. -/
abbrev nerveSS : SimplicialObject TopCat.{0} :=
  Functor.pi' (fun _ => 𝟭 _) ⋙ nerveOne ⋙ DeltaGenerated.deltaGeneratedToTop

/-- A `k`-simplex of the nerve as a monotone map `[k] → [1]`. -/
def sval {k : ℕ} (v : nerveSS _⦋k⦌) : Fin (k + 1) →o Fin 2 := v

/-- Every path in a level of the nerve is constant. -/
theorem nerveSS_joined {k : ℕ} (a b : nerveSS _⦋k⦌) (h : Joined a b) : a = b :=
  eq_of_joined_discrete (Y := Fin (k + 1) →o Fin 2) a b h

/-- A map `I → X_k` is constant. -/
theorem nerveSS_const {k : ℕ} (γ : C(I, nerveSS _⦋k⦌)) (t : I) : γ t = γ 0 := by
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  exact nerveSS_joined _ _ ((PathConnectedSpace.joined t 0).map γ.continuous)

/-- The source and target vertices of an edge. -/
theorem sval_δ_one (f : nerveSS _⦋1⦌) : sval (nerveSS.δ 1 f) 0 = sval f 0 := rfl

/-- The target vertex of an edge. -/
theorem sval_δ_zero (f : nerveSS _⦋1⦌) : sval (nerveSS.δ 0 f) 0 = sval f 1 := rfl

/-- Vertices are determined by their value. -/
theorem vertex_ext {x y : nerveSS _⦋0⦌} (h : sval x 0 = sval y 0) : x = y := by
  have h' : ∀ i : Fin 1, sval x i = sval y i := fun i => by rw [Fin.fin_one_eq_zero i]; exact h
  exact (OrderHom.ext _ _ (funext h') : sval x = sval y)

/-- An edge `f` with `f 0 < f 1` (the edge `0 → 1`) is not invertible. -/
theorem not_isInvertible_nerveSS (f : nerveSS _⦋1⦌) (h₀ : sval f 0 = 0) (h₁ : sval f 1 = 1) :
    ¬ nerveSS.IsInvertible f := by
  rintro ⟨x, y, a, b, -, -, ⟨hf, -⟩, -, -, -, -⟩
  obtain ⟨q, -⟩ := Quotient.exists_rep b
  obtain ⟨⟨γ, g, _⟩, hγ₀, hγ₁⟩ := q
  have e₁ : (γ 0).1 = (γ 1).1 := nerveSS_joined _ _
    ⟨⟨⟨fun t => (γ t).1, by fun_prop⟩, rfl, rfl⟩⟩
  have e₂ : (γ 0).2 = (γ 1).2 := nerveSS_joined _ _
    ⟨⟨⟨fun t => (γ t).2, by fun_prop⟩, rfl, rfl⟩⟩
  rw [hγ₀, hγ₁] at e₁ e₂
  have hx := congrArg (fun v => sval v 0) (congrArg Prod.fst hf)
  have hy := congrArg (fun v => sval v 0) (congrArg Prod.snd hf)
  have g₀ := congrArg (fun v => sval v 0) e₁
  have g₁ := congrArg (fun v => sval v 0) e₂
  simp only [sval_δ_one, sval_δ_zero] at hx hy g₀ g₁
  have hg : sval g 0 ≤ sval g 1 := (sval g).monotone (by decide)
  have : sval g 1 = 0 := g₁.trans (hx.symm.trans h₀)
  have : sval g 0 = 1 := g₀.trans (hy.symm.trans h₁)
  simp_all

/-- In the Delta-generated coreflection of a space whose paths are constant, every path
is constant. -/
theorem eq_of_joined_coreflect {T : TopCat.{0}} (hT : ∀ a b : T, Joined a b → a = b)
    (a b : TopCat.toDeltaGenerated.obj T) (h : Joined a b) : a = b :=
  hT a b (h.map (DeltaGenerated.coreflectorAdjunction.counit.app T).hom.continuous)

/-- Two edges with the same vertices are equal. -/
theorem edge_ext {f g : nerveSS _⦋1⦌} (h₀ : sval f 0 = sval g 0) (h₁ : sval f 1 = sval g 1) :
    f = g := by
  have h' : ∀ i : Fin 2, sval f i = sval g i := fun i => by
    fin_cases i
    exacts [h₀, h₁]
  exact (OrderHom.ext _ _ (funext h') : sval f = sval g)

/-- The discrete nerve of `[1]` is a Segal space. -/
theorem isSegalSpace_nerveSS : nerveSS.IsSegalSpace := by
  intro m
  refine weq_of_bijective _ (eq_of_joined_coreflect fun a b ⟨γ⟩ => ?_) ⟨fun s s' h => ?_, ?_⟩
  · refine Subtype.ext (Prod.ext (funext fun i => nerveSS_joined _ _
      (Joined.map ⟨γ⟩ (f := fun e => e.1.1 i) (by fun_prop))) (funext fun i =>
        ContinuousMap.ext fun t => nerveSS_joined _ _
          (Joined.map ⟨γ⟩ (f := fun e => e.1.2 i t) (by fun_prop))))
  · have he : ∀ i : Fin (m + 1), nerveSS.map (mkOfSucc i).op s = nerveSS.map (mkOfSucc i).op s' :=
      fun i => congrFun (congrArg Prod.fst (congrArg Subtype.val h)) i
    have hj : ∀ j, sval s j = sval s' j := fun j => by
      induction j using Fin.cases with
      | zero => exact congrArg (fun v : nerveSS _⦋1⦌ => sval v 0) (he 0)
      | succ i => exact congrArg (fun v : nerveSS _⦋1⦌ => sval v 1) (he i)
    exact (OrderHom.ext _ _ (funext hj) : sval s = sval s')
  · rintro ⟨⟨e, γ⟩, hγ⟩
    have hv : ∀ k : Fin m, sval (e k.castSucc) 1 = sval (e k.succ) 0 := fun k => by
      have h := nerveSS_const (γ k) 1
      rw [(hγ k).1, (hγ k).2] at h
      exact (congrArg (fun v => sval v 0) h).symm
    let F : Fin (m + 2) → Fin 2 := Fin.cases (sval (e 0) 0) (fun i => sval (e i) 1)
    have hF : ∀ i : Fin (m + 1), F i.castSucc = sval (e i) 0 := fun i => by
      induction i using Fin.cases with
      | zero => rfl
      | succ k => exact hv k
    have hmono : Monotone F := Fin.monotone_iff_le_succ.2 fun i => by
      rw [hF]
      exact (sval (e i)).monotone (by decide)
    let s : nerveSS _⦋m + 1⦌ := (⟨F, hmono⟩ : Fin (m + 2) →o Fin 2)
    have hedge : ∀ i : Fin (m + 1), nerveSS.map (mkOfSucc i).op s = e i := fun i =>
      edge_ext (hF i) rfl
    refine ⟨s, Subtype.ext (Prod.ext (funext hedge) (funext fun i =>
      ContinuousMap.ext fun t => ?_))⟩
    change nerveSS.δ 0 (nerveSS.map (mkOfSucc i.castSucc).op s) = γ i t
    rw [hedge, nerveSS_const (γ i) t, (hγ i).1]

/-- The discrete nerve of `[1]` is complete (its invertible edges are the degenerate
ones). -/
theorem isComplete_nerveSS : nerveSS.IsComplete := by
  refine ⟨fun x => isInvertible_σ _ x, weq_of_bijective _
    (eq_of_joined_coreflect fun a b h => Subtype.ext (nerveSS_joined _ _
      (h.map continuous_subtype_val))) ⟨fun x y h => vertex_ext
        (congrArg (fun v : nerveSS.invertibles => sval v.1 0) h), ?_⟩⟩
  rintro ⟨f, hf⟩
  by_cases hab : sval f 0 = sval f 1
  · exact ⟨nerveSS.δ 1 f, Subtype.ext (edge_ext rfl hab)⟩
  · have key : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b = 1 := by decide
    obtain ⟨h₀, h₁⟩ := key _ _ ((sval f).monotone (by decide)) hab
    exact absurd hf (not_isInvertible_nerveSS f h₀ h₁)

/-- The discrete nerve of `[1]` as an (∞,1)-category: the 1-category `0 → 1`. -/
abbrev nerveCat : InftyNCategory.{0} 1 :=
  ⟨nerveOne, (isCompleteSegalSpace_one_iff nerveOne).2 ⟨isSegalSpace_nerveSS, isComplete_nerveSS⟩⟩

/-- Every path in a level `X_{i,k}` of `nerveOne` is constant (the levels are discrete). -/
theorem level_nerveOne_joined {i : ℕ} {k : Fin 0 → SimplexCategoryᵒᵖ}
    (a b : (level nerveOne i).obj k) (h : Joined a b) : a = b :=
  eq_of_joined_discrete (Y := Fin (_ + 1) →o Fin 2) a b h

/-- Every path in `Hom_{N[1]}(x, y)_k` is constant: the two paths and the edge of a
triple are each carried to paths in a discrete level. -/
theorem homSpace_nerveOne_joined (x y : nerveOne.obj fun _ => op ⦋0⦌)
    (k : Fin 0 → SimplexCategoryᵒᵖ) (a b : homSpace nerveOne x y k) (h : Joined a b) : a = b :=
  Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => level_nerveOne_joined _ _
      (h.map (f := fun e : homSpace nerveOne x y k => e.1.1 t) (by fun_prop)))
    (Prod.ext
      (level_nerveOne_joined _ _
        (h.map (f := fun e : homSpace nerveOne x y k => e.1.2.1) (by fun_prop)))
      (ContinuousMap.ext fun t => level_nerveOne_joined _ _
        (h.map (f := fun e : homSpace nerveOne x y k => e.1.2.2 t) (by fun_prop)))))

/-- Agreement (Lurie, Remark 1.2.8: `Ω C = Map_C(1, 1)`): the looping `Ω_x X` at the base object
`x` (the role of the unit `1` in this model, which carries no monoidal structure) is the mapping
object `Map_X(x, x) = Hom_X(x, x)`, levelwise the space of triples `(γ, f, δ)` from `x` to `x`.
Catalogue: qt-con-looping-c-map-c-1-1-of-a-symmetric-monoidal-2-category. -/
theorem looping_agreement {m : ℕ} (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{0})
    (x : X.obj fun _ => op ⦋0⦌) :
    looping X x = homObject X x x ∧
      ∀ k : Fin m → SimplexCategoryᵒᵖ, ((looping X x).obj k : Type) = homSpace X x x k :=
  ⟨rfl, fun _ => rfl⟩

/-- Agreement (Lurie, Definition 1.3.9: an (∞,0)-category is by definition a space): regarding a
space as an (∞,0)-category is a bijection from spaces onto (∞,0)-categories, and the (∞,0)-category
of `X` has `X` as its (only) level.
Catalogue: qt-def-0-category-defined-as-a-topological-space. -/
theorem ofSpace_agreement :
    Function.Bijective InftyNCategory.ofSpace.{0} ∧
      ∀ (X : DeltaGenerated.{0}) (k : Fin 0 → SimplexCategoryᵒᵖ),
        (InftyNCategory.ofSpace X).obj.obj k = X := by
  refine ⟨⟨fun X Y h => congrArg (fun C : InftyNCategory.{0} 0 => C.obj.obj fun i => i.elim0) h,
    fun C => ⟨C.obj.obj fun i => i.elim0, ?_⟩⟩, fun _ _ => rfl⟩
  have hk : ∀ k : Fin 0 → SimplexCategoryᵒᵖ, k = fun i => i.elim0 :=
    fun _ => funext fun i => i.elim0
  refine ObjectProperty.FullSubcategory.ext
    (CategoryTheory.Functor.ext (fun k => by rw [hk k]; rfl) ?_)
  intro k k' f
  obtain rfl : k = k' := (hk k).trans (hk k').symm
  obtain rfl : f = 𝟙 k := funext fun i => i.elim0
  simp

/-- Agreement (Lurie, Definition 2.1.23): the nerve of an ordinary category is
an (∞,1)-category in Mathlib's quasicategory model (`SSet.Quasicategory`), and for `[1] = {0 < 1}`
its discrete simplicial space is an (∞,1)-category in the source's model: a Segal space
(Definition 2.1.15) satisfying completeness (Definition 2.1.22), i.e. a complete Segal space. The
two models are equivalent homotopy theories; this records their agreement on this example only.
Catalogue: qt-def-1-category. -/
theorem quasicategory_agreement :
    (∀ (C : Type) [Category.{0} C], SSet.Quasicategory (nerve C)) ∧
      SSet.Quasicategory (nerve (Fin 2)) ∧ nerveSS.IsSegalSpace ∧ nerveSS.IsComplete ∧
        NFoldSimplicialObject.IsCompleteSegalSpace nerveOne :=
  ⟨fun _ _ => inferInstance, inferInstance, isSegalSpace_nerveSS, isComplete_nerveSS,
    (isCompleteSegalSpace_one_iff nerveOne).2 ⟨isSegalSpace_nerveSS, isComplete_nerveSS⟩⟩

/-- Agreement (Lurie p. 38, the motivating example `Cat`): Mathlib's `Bicategory` structure on
`Cat` has categories as objects, functors as 1-morphisms (up to the wrapper `Cat.Hom`) and natural
transformations as 2-morphisms (up to `Cat.Hom₂`); composition of 1-morphisms is composition of
functors and vertical composition of 2-morphisms is that of natural transformations.
Catalogue: qt-def-2-category. -/
theorem bicategory_agreement :
    Nonempty (Bicategory.{0, 0} Cat.{0, 0}) ∧
      (∀ C D : Cat.{0, 0}, Nonempty ((C ⟶ D) ≃ (C ⥤ D))) ∧
      (∀ {C D : Cat.{0, 0}} (F G : C ⟶ D), Nonempty ((F ⟶ G) ≃ (F.toFunctor ⟶ G.toFunctor))) ∧
      (∀ {C D E : Cat.{0, 0}} (F : C ⟶ D) (G : D ⟶ E),
        (F ≫ G).toFunctor = F.toFunctor ⋙ G.toFunctor) ∧
      (∀ {C D : Cat.{0, 0}} {F G H : C ⟶ D} (η : F ⟶ G) (θ : G ⟶ H),
        (η ≫ θ).toNatTrans = η.toNatTrans ≫ θ.toNatTrans) :=
  ⟨⟨inferInstance⟩, fun C D => ⟨Cat.Hom.equivFunctor C D⟩,
    fun _ _ => ⟨⟨Cat.Hom₂.toNatTrans, Cat.Hom₂.ofNatTrans, fun _ => rfl, fun _ => rfl⟩⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Agreement (Lurie, Definition 2.3.11, two-sided): a bicategory `E` in which every 1-morphism
has a right adjoint (`Bicategory.HasRightAdjoints`, clause (1)) and every 1-morphism has a left
adjoint (clause (2)) is exactly one where (1) every `f : X → Y` has some `g : Y → X` and a
2-morphism `u : 𝟙 X ⟶ f ≫ g` which is the unit of an adjunction `f ⊣ g`, and (2)
every `g : Y → X` has some `f : X → Y` and such a `u` which is the unit of an adjunction `f ⊣ g`.
Catalogue: qt-def-2-category-with-adjoints-for-1-morphisms. -/
theorem hasRightAdjoints_agreement (B : Type) [Bicategory.{0, 0} B] :
    (Bicategory.HasRightAdjoints B ∧ ∀ ⦃a b : B⦄ (g : b ⟶ a), Bicategory.IsRightAdjoint g) ↔
      (∀ ⦃a b : B⦄ (f : a ⟶ b), ∃ (g : b ⟶ a) (u : 𝟙 a ⟶ f ≫ g),
        ∃ adj : Bicategory.Adjunction f g, adj.unit = u) ∧
      (∀ ⦃a b : B⦄ (g : b ⟶ a), ∃ (f : a ⟶ b) (u : 𝟙 a ⟶ f ≫ g),
        ∃ adj : Bicategory.Adjunction f g, adj.unit = u) := by
  constructor
  · rintro ⟨hr, hl⟩
    refine ⟨fun a b f => ?_, fun a b g => ?_⟩
    · obtain ⟨⟨g, adj⟩⟩ := (hr f).nonempty
      exact ⟨g, adj.unit, adj, rfl⟩
    · obtain ⟨⟨f, adj⟩⟩ := (hl g).nonempty
      exact ⟨f, adj.unit, adj, rfl⟩
  · rintro ⟨hr, hl⟩
    refine ⟨fun a b f => ?_, fun a b g => ?_⟩
    · obtain ⟨g, -, adj, -⟩ := hr f
      exact Bicategory.IsLeftAdjoint.mk adj
    · obtain ⟨f, -, adj, -⟩ := hl g
      exact Bicategory.IsRightAdjoint.mk adj

end LurieSanity
