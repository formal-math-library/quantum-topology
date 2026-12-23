import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily.Witnesses.Steps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.LevelMaps

/-!
# Edges over two steps

In a family on correspondences over the operations of the factorisation operad an edge over two
successive steps is, at each point over both, a map from the tensor product of two values to a
third.

## Main definitions and results

* `LanglandsStatement.AutomorphicFamilySanity.IsValueAt x v M`: the values of a simplex.
* `LanglandsStatement.AutomorphicFamilySanity.IsConvolutionMap F G v m`: the maps from the tensor
  product of the values of `F` at the two steps of `v` to the value of `G` at their composite.
* `LanglandsStatement.AutomorphicFamilySanity.existsUnique_value_joinTwo`: an edge over two steps
  has one such value at each point over both.
-/

noncomputable section

universe w

open CategoryTheory Simplicial Opposite Limits MonoidalCategory InfinityCat

namespace LanglandsStatement.AutomorphicFamilySanity

section Pullbacks

variable {A B C : SSet.{w}} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ}

/-- Elements of a pullback agree when their projections do. -/
theorem pullback_ext {v w : (pullback f g) _⦋n⦌}
    (h₁ : (pullback.fst f g).app _ v = (pullback.fst f g).app _ w)
    (h₂ : (pullback.snd f g).app _ v = (pullback.snd f g).app _ w) : v = w :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h₁).trans (SSet.yonedaEquiv_symm_comp _ _).symm))
    ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h₂).trans (SSet.yonedaEquiv_symm_comp _ _).symm)))

/-- An element of a pullback from compatible elements. -/
theorem exists_pair (a : A _⦋n⦌) (b : B _⦋n⦌) (h : f.app _ a = g.app _ b) :
    ∃ w : (pullback f g) _⦋n⦌, (pullback.fst f g).app _ w = a ∧ (pullback.snd f g).app _ w = b := by
  have e : SSet.yonedaEquiv.symm a ≫ f = SSet.yonedaEquiv.symm b ≫ g :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  exact ⟨SSet.yonedaEquiv (pullback.lift _ _ e),
    (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ e)).trans (Equiv.apply_symm_apply _ a),
    (congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ e)).trans (Equiv.apply_symm_apply _ b)⟩

end Pullbacks

variable {W B E : SSet.{w}} {ω : W ⟶ nerve FactorisationOperation.{w}} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}}

/-- The simplex `x` has the value `M` at `v`, which lies over a part of its operations. -/
def IsValueAt {n m : ℕ} (x : (correspondenceFamily ω β p) _⦋n⦌) (v : W _⦋m⦌) (M : E _⦋m⦌) : Prop :=
  ∃ w : (partPoints ω x.1) _⦋m⦌,
    (pullback.snd (nerveMap (SubOperation.toOperation x.1)) ω).app _ w = v ∧ x.2.1.app _ w = M

variable (ω) in
/-- The edge `e` goes from `v` to its part over `f`. -/
def IsPart {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ') (v : W _⦋0⦌) (e : W _⦋1⦌) : Prop :=
  W.δ 1 e = v ∧ ω.app _ e = ComposableArrows.mk₁ f

/-- The members of `M` at the positions given by `φ`, pulled back along `e`, are the value of `F` at
the end of `e`. -/
def IsPulledBack (M : E _⦋0⦌) (φ : NFin.{w} _⦋1⦌) (e : W _⦋1⦌)
    (F : (correspondenceFamily ω β p) _⦋0⦌) : Prop :=
  ∃ c : E _⦋1⦌, IsCoCartesianEdge p c ∧ p.app _ c = (β.app _ e, φ) ∧ E.δ 1 c = M ∧
    IsValueAt F (W.δ 0 e) (E.δ 0 c)

/-- `m` is a map from a tensor product of two members to a third: these are the values of `F` at the
two steps of `v` and the value of `G` at their composite. -/
structure IsConvolutionMap (F G : (correspondenceFamily ω β p) _⦋0⦌) (v : W _⦋0⦌)
    (m : E _⦋1⦌) : Prop where
  proj : p.app _ m = (B.σ 0 (β.app _ v), (NFin.fold 2).edge)
  input (s : Fin 2) {e} (he : IsPart ω (toStep s) v e) :
    IsPulledBack (E.δ 1 m) (NFin.rho 2 s).edge e F
  output {e} (he : IsPart ω toComposite v e) :
    IsPulledBack (E.δ 0 m) (NFin.σ 0 (NFin.pt 1)) e G

/-- A map to `{*, 1}` is determined by the positions that go to the base point. -/
theorem mk₁_eq_of_eq_none_iff {m m' n : ℕ} (φ : FinPtd.of.{w} m ⟶ FinPtd.of n)
    (ψ : FinPtd.of.{w} m' ⟶ FinPtd.of 1) (hm : m = m') (hn : n = 1)
    (h : ∀ i : Fin m, φ i = none ↔ ψ (Fin.cast hm i) = none) :
    ComposableArrows.mk₁ φ = ComposableArrows.mk₁ ψ := by
  subst hm hn
  refine congrArg ComposableArrows.mk₁ (funext fun (i : Fin m) => ?_)
  rcases hj : φ i with _ | j
  · exact ((h i).1 hj).symm
  · obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 fun e =>
      Option.some_ne_none j (hj.symm.trans ((h i).2 e))
    exact (congrArg some (Subsingleton.elim (α := Fin 1) j j')).trans hj'.symm

/-- An edge has a value along each map of parts, over its algebras and positions. -/
theorem exists_partValue (x : (correspondenceFamily ω β p) _⦋1⦌)
    {a b : SubOperation FactorisationOperad.toFinPtd x.1} (f : a ⟶ b) {e : W _⦋1⦌}
    (he : ω.app _ e = ComposableArrows.mk₁ ((SubOperation.toOperation x.1).map f)) :
    ∃ w : (partPoints ω x.1) _⦋1⦌,
      (pullback.fst (nerveMap (SubOperation.toOperation x.1)) ω).app _ w = ComposableArrows.mk₁ f ∧
        (pullback.snd (nerveMap (SubOperation.toOperation x.1)) ω).app _ w = e ∧
        p.app _ (x.2.1.app _ w) =
          (β.app _ e, ComposableArrows.mk₁ ((SubOperation.toFinPtd x.1).map f)) := by
  have h {C : Type w} [Category.{0} C] (F : SubOperation _ x.1 ⥤ C) :
      (nerveMap F).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (F.map f) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨w, hw, rfl⟩ := exists_pair _ _ _ _ ((h (SubOperation.toOperation x.1)).trans he.symm)
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app x.2.2.1 (op ⦋1⦌)) w
  exact ⟨w, hw, rfl, hx.trans (Prod.ext rfl ((congrArg _ hw).trans (h _)))⟩

/-- Along a map of parts of one level the value is pulled back. -/
theorem isPulledBack_of_level (x : (correspondenceFamily ω β p) _⦋1⦌)
    {a b : SubOperation FactorisationOperad.toFinPtd x.1} (f : a ⟶ b) (hl : a.level = b.level)
    {φ : NFin.{w} _⦋1⦌} (hφ : ComposableArrows.mk₁ ((SubOperation.toFinPtd x.1).map f) = φ)
    {e : W _⦋1⦌} (he : ω.app _ e = ComposableArrows.mk₁ ((SubOperation.toOperation x.1).map f))
    {u : (partPoints ω x.1) _⦋0⦌}
    (hu : (pullback.fst (nerveMap (SubOperation.toOperation x.1)) ω).app _ u =
      ComposableArrows.mk₀ a)
    (hu' : (pullback.snd (nerveMap (SubOperation.toOperation x.1)) ω).app _ u = W.δ 1 e) (i : Fin 2)
    (r : SubOperation FactorisationOperad.toFinPtd ((correspondenceFamily ω β p).δ i x).1)
    (hr : (SubOperation.restrict x.1 (SimplexCategory.δ i).toOrderHom).obj r = b) :
    IsPulledBack (x.2.1.app _ u) φ e ((correspondenceFamily ω β p).δ i x) := by
  obtain ⟨w, hw, hwe, hwp⟩ := exists_partValue x f he
  have h₁ : (nerve _).δ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ a :=
    ComposableArrows.ext₀ rfl
  have h₀ : (nerve _).δ 0 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ b :=
    ComposableArrows.ext₀ rfl
  have hwu : (partPoints ω x.1).δ 1 w = u :=
    pullback_ext _ _
      ((SSet.δ_naturality_apply _ 1 w).trans ((congrArg _ hw).trans (h₁.trans hu.symm)))
      ((SSet.δ_naturality_apply _ 1 w).trans ((congrArg _ hwe).trans hu'.symm))
  refine ⟨x.2.1.app _ w, x.2.2.2 _ ((congrArg SubOperation.IsLevelEdge hw).mpr hl),
    hwp.trans (Prod.ext rfl hφ),
    (SSet.δ_naturality_apply x.2.1 1 w).symm.trans (congrArg _ hwu), ?_⟩
  subst hr
  let τ := (SimplexCategory.δ i).toOrderHom
  have hr : (nerveMap (SubOperation.toOperation ((correspondenceFamily ω β p).δ i x).1)).app
      (op ⦋0⦌) (ComposableArrows.mk₀ r) = (nerve FactorisationOperation.{w}).δ 0
        (ComposableArrows.mk₁ ((SubOperation.toOperation x.1).map f)) := ComposableArrows.ext₀ rfl
  obtain ⟨w', hw', hwe'⟩ := exists_pair _ ω _ _
    (hr.trans ((congrArg _ he).symm.trans (SSet.δ_naturality_apply _ 0 e).symm))
  refine ⟨w', hwe', Eq.trans (congrArg (x.2.1.app (op ⦋0⦌)) (?_ : _ = (partPoints ω x.1).δ 0 w))
    (SSet.δ_naturality_apply x.2.1 0 w)⟩
  have h₂ : partPoints.restrict ω x.1 τ ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ nerveMap (SubOperation.restrict x.1 τ) := pullback.lift_fst _ _ _
  have h₃ : partPoints.restrict ω x.1 τ ≫ pullback.snd _ _ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  refine pullback_ext _ _ ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app h₃ _) w').trans
    (hwe'.trans ((SSet.δ_naturality_apply _ 0 w).trans (congrArg _ hwe)).symm))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) w').trans ?_
  refine (congrArg ((nerveMap (SubOperation.restrict x.1 τ)).app (op ⦋0⦌)) hw').trans
    (Eq.trans ?_ ((SSet.δ_naturality_apply _ 0 w).trans ((congrArg _ hw).trans h₀)).symm)
  exact ComposableArrows.ext₀ rfl

/-- **An edge over two steps is a map out of a tensor product**: at each point over both it has one
value that is a map from the tensor product of the values of its source at the two steps to the
value of its target at their composite. -/
theorem existsUnique_value_joinTwo (x : (correspondenceFamily ω β p) _⦋1⦌)
    (hx : x.1 = ComposableArrows.mk₁ joinTwo) (v : W _⦋0⦌)
    (hv : ω.app _ v = ComposableArrows.mk₀ twoSteps) :
    ∃! m : E _⦋1⦌, IsValueAt x (W.σ 0 v) m ∧ IsConvolutionMap
      ((correspondenceFamily ω β p).δ 1 x) ((correspondenceFamily ω β p).δ 0 x) v m := by
  obtain ⟨σ, S, hS⟩ := x
  obtain rfl : σ = ComposableArrows.mk₁ joinTwo := hx
  let x : (correspondenceFamily ω β p) _⦋1⦌ := ⟨ComposableArrows.mk₁ joinTwo, S, hS⟩
  let P := SubOperation FactorisationOperad.toFinPtd (ComposableArrows.mk₁ joinTwo.{w})
  let a : P := ⟨0, 0, 1, le_rfl, Fin.zero_le _, (0 : Fin 1)⟩
  let b : P := ⟨0, 1, 1, Fin.zero_le _, le_rfl, (0 : Fin 1)⟩
  let f : a ⟶ b := ⟨le_rfl, Fin.zero_le _, le_rfl, rfl⟩
  have hv' : ω.app _ (W.σ 0 v) = ComposableArrows.mk₁ ((SubOperation.toOperation _).map f) :=
    (SSet.σ_naturality_apply _ 0 v).trans ((congrArg _ hv).trans (nerve.σ₀_mk₀_eq _))
  obtain ⟨w, hw, hwv, hwp⟩ := exists_partValue x f hv'
  have h₁ : (nerve P).δ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ a :=
    ComposableArrows.ext₀ rfl
  have h₀ : (nerve P).δ 0 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ b :=
    ComposableArrows.ext₀ rfl
  refine ⟨S.app _ w, ⟨⟨w, hwv, rfl⟩, ?_, fun s e he => ?_, fun {e} he => ?_⟩, ?_⟩
  · refine hwp.trans (Prod.ext (SSet.σ_naturality_apply _ 0 v) ?_)
    refine mk₁_eq_of_eq_none_iff _ (FinPtd.fold 2) rfl rfl fun i => iff_of_false ?_ nofun
    exact fun h => (SatakeTheory.PartValues.leavesMap_eq_none_iff f i).1 h (0 : Fin 1)
      (SubOperation.mem_leaves.2 rfl) rfl
  · let p : P := ⟨0, 0, 0, le_rfl, le_rfl, s⟩
    let g : a ⟶ p := ⟨le_rfl, le_rfl, Fin.zero_le _, rfl⟩
    have h := isPulledBack_of_level x g rfl (φ := (NFin.rho 2 s).edge) ?_ he.2
      (u := (partPoints _ _).δ 1 w)
      ((SSet.δ_naturality_apply _ 1 w).trans ((congrArg _ hw).trans h₁))
      ((SSet.δ_naturality_apply _ 1 w).trans ((congrArg _ hwv).trans
        ((SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v).trans he.1.symm)))
      1 ⟨0, 0, 0, le_rfl, le_rfl, s⟩ rfl
    · rwa [SSet.δ_naturality_apply] at h
    have hp (j : Fin 2) : j ∈ p.leaves ↔ j = s :=
      SatakeTheory.PartValues.mem_leaves_position (π := FactorisationOperad.toFinPtd)
        (σ := ComposableArrows.mk₁ joinTwo) (l := 0)
    refine mk₁_eq_of_eq_none_iff _ (FinPtd.rho 2 s) rfl (Finset.card_eq_one.2 ⟨s, Finset.ext
      fun j => (hp j).trans Finset.mem_singleton.symm⟩) fun i => ?_
    have hi : Fin.cast rfl i = a.leaves.orderEmbOfFin rfl i :=
      congrFun (Finset.orderEmbOfFin_unique (s := a.leaves) rfl (f := Fin.cast rfl)
        (fun _ => SubOperation.mem_leaves.2 rfl) fun _ _ h => h) i
    refine (SatakeTheory.PartValues.leavesMap_eq_none_iff g i).trans ⟨fun h => if_neg fun e => ?_,
      fun h j hj e => ?_⟩
    · exact h s ((hp s).2 rfl) (congrArg some (hi.symm.trans e))
    · exact Option.some_ne_none _ ((if_pos (hi.trans
        ((Option.some_injective _ e).trans ((hp j).1 hj)))).symm.trans h)
  · let q : P := ⟨1, 1, 1, le_rfl, le_rfl, (0 : Fin 1)⟩
    let g : b ⟶ q := ⟨Fin.zero_le _, le_rfl, le_rfl, rfl⟩
    have h := isPulledBack_of_level x g rfl (φ := NFin.σ 0 (NFin.pt 1)) ?_ he.2
      (u := (partPoints _ _).δ 0 w)
      ((SSet.δ_naturality_apply _ 0 w).trans ((congrArg _ hw).trans h₀))
      ((SSet.δ_naturality_apply _ 0 w).trans ((congrArg _ hwv).trans
        ((SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) v).trans he.1.symm)))
      0 ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩ rfl
    · rwa [SSet.δ_naturality_apply] at h
    refine (mk₁_eq_of_eq_none_iff _ (𝟙 (FinPtd.of 1)) rfl rfl fun i => iff_of_false ?_ nofun).trans
      (nerve.σ₀_mk₀_eq _).symm
    exact fun h => (SatakeTheory.PartValues.leavesMap_eq_none_iff g i).1 h (0 : Fin 1)
      (SubOperation.mem_leaves.2 rfl) (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  · rintro _ ⟨⟨w', hw', rfl⟩, hm⟩
    have hP (p : P) (hp : (SubOperation.toOperation _).obj p = twoSteps) : p = a ∨ p = b := by
      obtain ⟨i, j, l, hij, hjl, r⟩ := p
      have hi := congrArg (fun ρ : FactorisationOperation.{w} => ρ.src.index.card) hp
      have hl := congrArg (fun ρ : FactorisationOperation.{w} => ρ.tgt.index.card) hp
      obtain rfl | rfl := (by decide : ∀ i : Fin (1 + 1), i = 0 ∨ i = 1) i
      · obtain rfl | rfl := (by decide : ∀ i : Fin (1 + 1), i = 0 ∨ i = 1) l
        · exact absurd (show 2 = 1 from hl) (by decide)
        obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl | rfl := (by decide : ∀ i : Fin (1 + 1), i = 0 ∨ i = 1) j
        exacts [Or.inl rfl, Or.inr rfl]
      · exact absurd (show 1 = 2 from hi) (by decide)
    refine congrArg (S.app _) (pullback_ext _ _ (Eq.trans ?_ hw.symm) (hw'.trans hwv.symm))
    let c : ComposableArrows P 1 := (pullback.fst (nerveMap (SubOperation.toOperation
      (ComposableArrows.mk₁ joinTwo))) ω).app _ w'
    have hc : (nerveMap (SubOperation.toOperation (ComposableArrows.mk₁ joinTwo))).app (op ⦋1⦌) c =
        ComposableArrows.mk₁ (𝟙 twoSteps) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := nerveMap (SubOperation.toOperation (ComposableArrows.mk₁ joinTwo))) (g := ω))
          (op ⦋1⦌)) w').trans ((congrArg _ hw').trans hv')
    have hc' : (nerveMap (SubOperation.toFinPtd (ComposableArrows.mk₁ joinTwo))).app (op ⦋1⦌) c =
        ComposableArrows.mk₁ (FinPtd.fold.{w} 2) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hS.1 (op ⦋1⦌)) w'
      exact congrArg Prod.snd (h.symm.trans hm.proj)
    refine ComposableArrows.ext₁
      ((hP _ (congrArg ComposableArrows.left hc)).resolve_right fun h => ?_)
      ((hP _ (congrArg ComposableArrows.right hc)).resolve_left fun h => ?_)
      (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
    · exact absurd ((congrArg (fun p : P => p.leaves.card) h).symm.trans (congrArg
        (fun d : ComposableArrows FinPtd.{w} 1 => d.left.card) hc') : 1 = 2) (by decide)
    · exact absurd ((congrArg (fun p : P => p.leaves.card) h).symm.trans (congrArg
        (fun d : ComposableArrows FinPtd.{w} 1 => d.right.card) hc') : 2 = 1) (by decide)

end LanglandsStatement.AutomorphicFamilySanity
