import Canon.Lemmas.ComplementaryLemmas.Spectral.OpenComponents
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.SSet.UliftWeakEquivalence

namespace ComplementaryLemmas.ModuleFunctor

universe u v w

open CategoryTheory Simplicial
open scoped unitInterval Topology.Homotopy

variable {X : Type u} [TopologicalSpace X] {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}
  (R₀ : R.Pi0Ring)

/-- Making the path components of an `E∞` ring space open gives an equivalent one: the identity is
an equivalence. -/
theorem isEquivalence_identity (R : EInfinityRingSpace P) :
    EInfinityRingSpace.Hom.IsEquivalence (openComponentsTo R) :=
  isEquivalence_openComponentsTo R

/-- The maps from `R`, with open path components, to an ordinary ring `S` are the ring maps from
`π₀R` to `S`. -/
theorem bijective_homOfPi0 (S : Type u) [CommRing S] :
    Function.Bijective (homOfPi0 R₀ (S := S)) := by
  have hmk (x : R₀.ring) : ∃ a : R.carrier, R₀.equiv.symm (.mk a) = x := by
    obtain ⟨a, ha⟩ := ZerothHomotopy.mk_surjective (R₀.equiv x)
    exact ⟨a, R₀.equiv.symm_apply_eq.2 ha⟩
  refine ⟨fun φ ψ h => RingHom.ext fun x => ?_, fun f => ?_⟩
  · obtain ⟨a, rfl⟩ := hmk x
    exact congrArg (fun f : (openComponents R).Hom (.ofCommRing P S) =>
      f.toContinuousMap (OpenComponents.of a)) h
  · choose a ha using hmk
    choose c _ using P.isEInfinity_add.2
    choose d _ using P.isEInfinity_mul.2
    let g (x : R.carrier) : S := f.toContinuousMap (OpenComponents.of x)
    have hg (x y : R.carrier) (h : R₀.equiv.symm (.mk x) = R₀.equiv.symm (.mk y)) : g x = g y := by
      obtain ⟨p⟩ : Joined x y := Quotient.exact (R₀.equiv.symm.injective h)
      let _ : TopologicalSpace S := ⊥
      have : DiscreteTopology S := ⟨rfl⟩
      have hI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
      have hc : Continuous fun t => g (p t) :=
        f.toContinuousMap.continuous.comp (OpenComponents.lift p.toContinuousMap).continuous
      have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
      simpa only [p.source, p.target] using this
    have hadd {n : ℕ} (y : Fin n → R₀.ring) : g (a (∑ i, y i)) = ∑ i, g (a (y i)) := by
      refine (hg _ (R.addAct.act (c n PUnit.unit) fun i => a (y i)) ?_).trans
        (f.isHom_add (c n PUnit.unit) fun i => OpenComponents.of (a (y i)))
      rw [ha, equiv_symm_mk_addAct]
      simp only [ha]
    have hmul {n : ℕ} (y : Fin n → R₀.ring) : g (a (∏ i, y i)) = ∏ i, g (a (y i)) := by
      refine (hg _ (R.mulAct.act (d n PUnit.unit) fun i => a (y i)) ?_).trans
        (f.isHom_mul (d n PUnit.unit) fun i => OpenComponents.of (a (y i)))
      rw [ha, equiv_symm_mk_mulAct]
      simp only [ha]
    let φ : R₀.ring →+* S :=
      { toFun x := g (a x)
        map_one' := by simpa using hmul (n := 0) fun i => i.elim0
        map_mul' x y := by simpa [Fin.prod_univ_two] using hmul ![x, y]
        map_zero' := by simpa using hadd (n := 0) fun i => i.elim0
        map_add' x y := by simpa [Fin.sum_univ_two] using hadd ![x, y] }
    exact ⟨φ, hom_ext (ContinuousMap.ext fun x => hg _ _ (ha _))⟩

/-- The group `pi0 A` is the set of path components of the simplicial set beneath `A`: two vertices
have the same class exactly if they lie in the same component. -/
theorem pi0_mk_eq_mk_iff (A : SimplicialObject AddCommGrpCat.{u}) (x y : A _⦋0⦌) :
    (QuotientAddGroup.mk x : pi0.obj A) = QuotientAddGroup.mk y ↔
      SSet.π₀.mk (X := ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat)).obj A) x =
        SSet.π₀.mk y := by
  refine QuotientAddGroup.eq.trans ⟨?_, fun h => ?_⟩
  · rintro ⟨e, he⟩
    have h1 : (A.δ 1).hom ((A.σ 0).hom x) = x :=
      ConcreteCategory.congr_hom (A.δ_comp_σ_succ (i := 0)) x
    have h0 : (A.δ 0).hom ((A.σ 0).hom x) = x :=
      ConcreteCategory.congr_hom (A.δ_comp_σ_self (i := 0)) x
    have h1' : (A.δ 1).hom ((A.σ 0).hom ((A.δ 1).hom e)) = (A.δ 1).hom e :=
      ConcreteCategory.congr_hom (A.δ_comp_σ_succ (i := 0)) _
    have h0' : (A.δ 0).hom ((A.σ 0).hom ((A.δ 1).hom e)) = (A.δ 1).hom e :=
      ConcreteCategory.congr_hom (A.δ_comp_σ_self (i := 0)) _
    refine SSet.π₀.sound (.mk ((A.σ 0).hom x + (e - (A.σ 0).hom ((A.δ 1).hom e))) ?_ ?_)
    · change (A.δ 1).hom _ = x
      rw [map_add, map_sub, h1, h1', sub_self, add_zero]
    · change (A.δ 0).hom _ = y
      have he' : (A.δ 0).hom e - (A.δ 1).hom e = -x + y := he
      rw [map_add, map_sub, h0, h0', he', add_neg_cancel_left]
  · replace h := (SSet.π₀.mk_eq_mk_iff _ _).1 h
    refine QuotientAddGroup.eq.1 ?_
    induction h with
    | rel x y h =>
      obtain ⟨e⟩ := h
      refine QuotientAddGroup.eq.2 ⟨e.edge, ?_⟩
      have h0 : (A.δ 0).hom e.edge = y := e.tgt_eq
      have h1 : (A.δ 1).hom e.edge = x := e.src_eq
      exact (congrArg₂ (· - ·) h0 h1).trans (sub_eq_neg_add y x)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A map of simplicial abelian groups which is a weak equivalence of simplicial sets is bijective
on the groups of path components. -/
theorem bijective_pi0_map {A B : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ B)
    (hf : SSet.IsWeakEquivalence
      (((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat)).map f)) :
    Function.Bijective (pi0.map f) := by
  have h := ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 hf).bijective_mapπ₀
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact (pi0_mk_eq_mk_iff A x y).2 (h.1 ((pi0_mk_eq_mk_iff B _ _).1 hab))
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨c, hc⟩ := h.2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨QuotientAddGroup.mk x, (pi0_mk_eq_mk_iff B _ _).2 hc⟩

/-- Weakly equivalent simplicial sets are contractible together. -/
theorem isContractible_iff {S T : SSet.{u}} {f : S ⟶ T} (hf : SSet.IsWeakEquivalence f) :
    SSet.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from S) ↔
      SSet.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from T) := by
  rw [← SSet.stdSimplex.isTerminalObj₀.hom_ext (f ≫ SSet.stdSimplex.isTerminalObj₀.from T)
    (SSet.stdSimplex.isTerminalObj₀.from S)]
  simp only [SSet.Ulift.isWeakEquivalence_iff_higherCat] at hf ⊢
  exact ⟨fun h => hf.of_comp_left h, fun h => hf.comp h⟩

/-- Equivalent functors to spaces have contractible values on the same objects. -/
theorem AreEquivalent.isContractible_iff {C : Type v} [Category.{w} C] {F G : C ⥤ SSet.{u}}
    (h : AreEquivalent F G) (X : C) :
    SSet.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (F.obj X)) ↔
      SSet.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (G.obj X)) := by
  induction h with
  | rel _ _ h => exact ModuleFunctor.isContractible_iff (h.choose_spec X)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The singular simplicial set of a point is contractible. -/
theorem isContractible_toSSet (T : TopCat.{u}) [Unique T] :
    SSet.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (TopCat.toSSet.obj T)) := by
  refine (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 ?_
  let i : Δ[0] ⟶ TopCat.toSSet.obj T :=
    SSet.yonedaEquiv.symm ((TopCat.toSSetObjEquiv _ _).symm (.const _ default))
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (TopCat.toSSet.obj T)) := by
    refine ⟨i, ?_, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    ext n x
    exact (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
  exact HigherCat.isWeakEquivalence_of_isIso _

end ComplementaryLemmas.ModuleFunctor
