import Canon.Lemmas.CircleCore.States.ConstantSheets
import Canon.Lemmas.CircleCore.Geometry.ClusterSpace
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# Field theories that do not see the lines beside a bordism

A map from the framed bordisms to an injectively fibrant target whose value at `⟨0⟩` is a point can
be moved in its path component so that its value at a bordism between lines does not depend on the
place of these lines. So a line that runs beside a bordism may be added as a degeneracy. If the map
is constant on sheets, it stays so.

## Main results

* `AdditionalLemmas.CircleCore.exists_moved_map_fixing`: a map is moved on some cells and not on others.
* `AdditionalLemmas.CircleCore.IsConstantOnClusters`, `AdditionalLemmas.CircleCore.exists_constant_clusters`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {A Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- **A map can be moved on some cells and kept on others**: it takes given values on the first, if
these are the end of a homotopy of its values there, and its own values on the second. -/
theorem exists_moved_map_fixing (hZ : IsInjectivelyFibrant (Functor.uncurry.obj Z))
    (kZ : ∀ m K, SSet.KanComplex ((Z.obj m).obj K)) (f : A ⟶ Z) {m₀ : SegalGamma}
    {B B' : NUpleSimplicialSpace.{u} n} (σ : B ⟶ A.obj m₀)
    (H : B ⋙ tensorRight Δ[1] ⟶ Z.obj m₀)
    (h₀ : ∀ K, SSet.ι₀ ≫ H.app K = σ.app K ≫ (f.app m₀).app K)
    (hc : ∀ {m : SegalGamma} (s s' : m₀ ⟶ m) {K} {l} (b b' : (B.obj K).obj l),
      ((A.map s).app K).app l ((σ.app K).app l b) = ((A.map s').app K).app l ((σ.app K).app l b') →
        ∀ t : (Δ[1] : SSet.{u}).obj l, ((Z.map s).app K).app l ((H.app K).app l (b, t)) =
          ((Z.map s').app K).app l ((H.app K).app l (b', t)))
    (τ : B' ⟶ A.obj m₀)
    (hτ : ∀ {m : SegalGamma} (s s' : m₀ ⟶ m) {K} {l} (b : (B.obj K).obj l) (b' : (B'.obj K).obj l),
      ((A.map s).app K).app l ((σ.app K).app l b) = ((A.map s').app K).app l ((τ.app K).app l b') →
        ∀ t : (Δ[1] : SSet.{u}).obj l, ((Z.map s).app K).app l ((H.app K).app l (b, t)) =
          ((Z.map s').app K).app l (((f.app m₀).app K).app l ((τ.app K).app l b'))) :
    ∃ f' : A ⟶ Z, SSet.π₀.mk (symmMonoidalFun.ofNatTrans f) =
        SSet.π₀.mk (symmMonoidalFun.ofNatTrans f') ∧
      (∀ K, σ.app K ≫ (f'.app m₀).app K = SSet.ι₁ ≫ H.app K) ∧
        ∀ K, τ.app K ≫ (f'.app m₀).app K = τ.app K ≫ (f.app m₀).app K := by
  let C : NUpleSimplicialSpace.{u} n :=
    { obj K :=
        { obj l := (B.obj K).obj l ⊕ (B'.obj K).obj l
          map θ := ↾Sum.map ((B.obj K).map θ) ((B'.obj K).map θ)
          map_id l := by
            ext (b | b)
            exacts [congrArg Sum.inl (Functor.map_id_apply _ _ _),
              congrArg Sum.inr (Functor.map_id_apply _ _ _)]
          map_comp θ θ' := by
            ext (b | b)
            exacts [congrArg Sum.inl (Functor.map_comp_apply _ _ _ _),
              congrArg Sum.inr (Functor.map_comp_apply _ _ _ _)] }
      map g :=
        { app l := ↾Sum.map ((B.map g).app l) ((B'.map g).app l)
          naturality l l' θ := by
            ext (b | b)
            exacts [congrArg Sum.inl (NatTrans.naturality_apply (B.map g) θ b),
              congrArg Sum.inr (NatTrans.naturality_apply (B'.map g) θ b)] }
      map_id K := by
        ext l (b | b)
        exacts [congrArg (fun t => Sum.inl (t.app l b)) (B.map_id K),
          congrArg (fun t => Sum.inr (t.app l b)) (B'.map_id K)]
      map_comp g g' := by
        ext l (b | b)
        exacts [congrArg (fun t => Sum.inl (t.app l b)) (B.map_comp g g'),
          congrArg (fun t => Sum.inr (t.app l b)) (B'.map_comp g g')] }
  let ρ : C ⟶ A.obj m₀ :=
    { app K :=
        { app l := ↾Sum.elim ((σ.app K).app l) ((τ.app K).app l)
          naturality l l' θ := by
            ext (b | b)
            exacts [NatTrans.naturality_apply (σ.app K) θ b,
              NatTrans.naturality_apply (τ.app K) θ b] }
      naturality K K' g := by
        ext l (b | b)
        exacts [congrArg (fun t => t.app l b) (σ.naturality g),
          congrArg (fun t => t.app l b) (τ.naturality g)] }
  let G : C ⋙ tensorRight Δ[1] ⟶ Z.obj m₀ :=
    { app K :=
        { app l := ↾fun x => Sum.elim (fun b => (H.app K).app l (b, x.2))
            (fun b => ((f.app m₀).app K).app l ((τ.app K).app l b)) x.1
          naturality l l' θ := by
            ext ⟨b | b, t⟩
            exacts [NatTrans.naturality_apply (H.app K) θ ((b, t) : (B.obj K ⊗ Δ[1]).obj l),
              NatTrans.naturality_apply (τ.app K ≫ (f.app m₀).app K) θ b] }
      naturality K K' g := by
        ext l ⟨b | b, t⟩
        exacts [congrArg (fun q => q.app l ((b, t) : (B.obj K ⊗ Δ[1]).obj l)) (H.naturality g),
          congrArg (fun q => q.app l b) ((τ ≫ f.app m₀).naturality g)] }
  obtain ⟨f', hf, hf'⟩ := exists_moved_map hZ kZ f ρ G
    (fun K => by
      ext l (b | b)
      exacts [congrArg (fun q => q.app l b) (h₀ K), rfl])
    fun s s' K l b b' h t => by
      obtain b | b := b <;> obtain b' | b' := b'
      · exact hc s s' b b' h t
      · exact hτ s s' b b' h t
      · exact (hτ s' s b' b h.symm t).symm
      · refine (congrArg (fun q => (q.app K).app l ((τ.app K).app l b)) (f.naturality s)).symm.trans
          (Eq.trans ?_
            (congrArg (fun q => (q.app K).app l ((τ.app K).app l b')) (f.naturality s')))
        exact congrArg (((f.app _).app K).app l) h
  refine ⟨f', hf, fun K => ?_, fun K => ?_⟩
  · ext l b
    exact congrArg (fun q => q.app l (Sum.inl b)) (hf' K)
  · ext l b
    exact congrArg (fun q => q.app l (Sum.inr b)) (hf' K)

section

variable {k : Fin 3 → ℕ} {l m m' : ℕ}

/-- The members of a tuple of unions. -/
theorem mem_gamma_iff (T : StableStrTuple (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 m k l)
    (s : Fin (m + 1) → Fin (m' + 1)) (j : Fin m') (z) :
    z ∈ (T.gamma s).1.2 j ↔ ∃ β : Fin m, s β.succ = j.succ ∧ z ∈ T.1.2 β := by
  simp [StableStrTuple.gamma]

/-- Unions of clusters that agree still agree when the lines have moved, or they are empty. -/
theorem Cluster.gamma_move {T T' : Cluster m k l} {s s' : Fin (m + 1) → Fin (m' + 1)}
    (h : T.bordism.gamma s = T'.bordism.gamma s') (c : Fin (l + 1) → ℝ) :
    (T.move c).bordism.gamma s = (T'.move c).bordism.gamma s' ∨
      (T.bordism.gamma s).1.2 = fun _ => ∅ := by
  by_cases hz : ∃ j z, z ∈ (T.bordism.gamma s).1.2 j
  · obtain ⟨j, z, hz⟩ := hz
    obtain ⟨β', -, hz'⟩ := (mem_gamma_iff T'.bordism s' j z).1 (h ▸ hz)
    obtain ⟨β, -, hz⟩ := (mem_gamma_iff _ _ _ _).1 hz
    have hI : T.bordism.1.1 = T'.bordism.1.1 := congrArg (fun p => p.1.1) h
    have hs : T.side = T'.side := (hI ▸ T.avoids β).side_eq (T'.avoids β') hz hz'
    refine .inl (Subtype.ext (Prod.ext ?_ (congrArg (fun p => p.1.2) h)))
    change withLines _ (IntSimplex.conv c _ _) = withLines _ (IntSimplex.conv c _ _)
    rw [hI, hs]
  · push Not at hz
    exact .inr (funext fun j => Set.eq_empty_iff_forall_notMem.2 (hz j))

/-- A cluster contains no sheet. -/
theorem Cluster.gamma_eq_empty {T : Cluster m k l} {S : Sheet k l} {s : Fin (m + 1) → Fin (m' + 1)}
    {s' : Fin 2 → Fin (m' + 1)} (h : T.bordism.gamma s = S.toFamily.toTuple.gamma s') :
    (T.bordism.gamma s).1.2 = fun _ => ∅ := by
  refine funext fun j => Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
  obtain ⟨β', hj, -⟩ := (mem_gamma_iff S.toFamily.toTuple s' j z).1 (h ▸ hz)
  have hI : T.bordism.1.1 = S.I := congrArg (fun p => p.1.1) h
  let v := ExtSimplex.vertex (0 : Fin (l + 1))
  let t : Fin 3 → ℝ := Fin.cases (((S.I 0).a 0 v + (S.I 0).b 0 v) / 2)
    fun i => ((S.I i.succ).a 0 v + (S.I i.succ).b (Fin.last _) v) / 2
  have h₀ := (S.I 0).lt 0 v
  have ht : (t, v) ∈ boxFamily S.I := Fin.cases
    ⟨left_lt_add_div_two.2 h₀, (add_div_two_lt_right.2 h₀).trans_le
      ((S.I 0).b_mono _ _ (Fin.zero_le _) v)⟩
    fun i => ⟨left_lt_add_div_two.2 ((S.I i.succ).a_zero_lt_b_last v),
      add_div_two_lt_right.2 ((S.I i.succ).a_zero_lt_b_last v)⟩
  have hp := S.toFamily.mem_graphInf.2 ⟨_, 0, ⟨S.mem_graph_of_mem ht, Submodule.zero_mem _⟩, rfl⟩
  obtain ⟨β, -, hp'⟩ := (mem_gamma_iff T.bordism s j _).1
    (h ▸ (mem_gamma_iff _ s' j _).2 ⟨β', hj, Fin.fin_one_eq_zero β' ▸ hp⟩)
  have h₁ := T.avoids β _ hp' 0
  rw [hI] at h₁
  generalize T.side 0 = i at h₁
  fin_cases i
  · exact (h₁.1 rfl).not_gt (add_div_two_lt_right.2 h₀)
  · exact (h₁.2 rfl).not_gt (left_lt_add_div_two.2 h₀)

end

/-- Maps to a diagram whose value at `⟨0⟩` is a point agree on empty bordisms. -/
theorem app_eq_of_isEmpty {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (h0 : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (f : PBordFrGamma 3 3 ⟶ R)
    {m : SegalGamma} {K L} {U U' : (((PBordFrGamma 3 3).obj m).obj K).obj L}
    (h : U.1.2 = fun _ => ∅) (h' : U'.1.2 = fun _ => ∅) :
    ((f.app m).app K).app L U = ((f.app m).app K).app L U' := by
  let e (U : (((PBordFrGamma 3 3).obj m).obj K).obj L) :
      (((PBordFrGamma 3 3).obj (0 : ℕ)).obj K).obj L :=
    ⟨(U.1.1, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩
  have he {U : (((PBordFrGamma 3 3).obj m).obj K).obj L} (h : U.1.2 = fun _ => ∅) :
      ((f.app m).app K).app L U =
        ((R.map (SegalGamma.unitHom m)).app K).app L (((f.app (0 : ℕ)).app K).app L (e U)) := by
    have hU : U = (((PBordFrGamma 3 3).map (SegalGamma.unitHom m)).app K).app L (e U) := by
      refine Subtype.ext (Prod.ext rfl (h.trans (funext fun j => Eq.symm ?_)))
      refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨β, -⟩ := Set.mem_iUnion.1 hz
      exact β.elim0
    exact (congrArg (((f.app m).app K).app L) hU).trans
      (congrArg (fun q => (q.app K).app L (e U)) (f.naturality (SegalGamma.unitHom m)))
  rw [he h, he h', (h0 K L).elim (((f.app (0 : ℕ)).app K).app L (e U))]

/-- The value of `f` at a cluster with at most `m` members does not depend on the place of the
lines. -/
def IsConstantOnClusters {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (f : PBordFrGamma 3 3 ⟶ R)
    (m : ℕ) : Prop :=
  ∀ {m' K L} (_ : m' ≤ m) (T T' : ((clusters m').obj K).obj L), T.side = T'.side →
    (∀ i : Fin 2, T.bordism.1.1 i.succ = T'.bordism.1.1 i.succ) → T.bordism.1.2 = T'.bordism.1.2 →
      ((f.app m').app K).app L T.bordism = ((f.app m').app K).app L T'.bordism

/-- **A field theory can be moved so that it does not see the lines beside bordisms**: its value at
a cluster does not depend on the place of the lines. On sheets it is not changed. -/
theorem exists_constant_clusters {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (kR : ∀ m K, SSet.KanComplex ((R.obj m).obj K))
    (h0 : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (f : PBordFrGamma 3 3 ⟶ R) (m : ℕ) :
    ∃ f' : PBordFrGamma 3 3 ⟶ R,
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans f) = SSet.π₀.mk (symmMonoidalFun.ofNatTrans f') ∧
      (∀ K, sheetsMap.app K ≫ (f'.app (1 : ℕ)).app K = sheetsMap.app K ≫ (f.app (1 : ℕ)).app K) ∧
      IsConstantOnClusters f' (m + 1) := by
  have key {m' : SegalGamma} (s : @Quiver.Hom SegalGamma _ (m + 1 : ℕ) m') {K L}
      (T : ((clusters (m + 1)).obj K).obj L) (t : (Δ[1] : SSet.{0}).obj L) : ((R.map s).app K).app L
        (((clustersContraction (m + 1) ≫ clustersMap (m + 1) ≫ f.app (m + 1 : ℕ)).app K).app L
          (T, t)) =
      ((f.app m').app K).app L ((T.move fun j =>
        (((SSet.stdSimplex.objEquiv t).toOrderHom j : ℕ) : ℝ)).bordism.gamma s.hom.toFun) :=
    (congrArg (fun g => (g.app K).app L (T.move fun j =>
      (((SSet.stdSimplex.objEquiv t).toOrderHom j : ℕ) : ℝ)).bordism) (f.naturality s)).symm
  let ι : @Quiver.Hom SegalGamma _ (1 : ℕ) (m + 1 : ℕ) := SegalGamma.ofFun ![1]
  have hι : ι ≫ SegalGamma.segalMorphism (m + 1) 0 = 𝟙 _ :=
    SegalGamma.hom_ext fun j => by fin_cases j <;> rfl
  obtain ⟨f', hf, hf', hs⟩ := exists_moved_map_fixing hR kR f (clustersMap (m + 1))
    (clustersContraction (m + 1) ≫ clustersMap (m + 1) ≫ f.app (m + 1 : ℕ))
    (fun K => congrArg (· ≫ (clustersMap (m + 1)).app K ≫ (f.app (m + 1 : ℕ)).app K)
      (ι₀_clustersContraction (m + 1) K))
    (fun s s' K L T T' h t => by
      rw [key, key]
      obtain h' | h' := Cluster.gamma_move h fun j =>
        (((SSet.stdSimplex.objEquiv t).toOrderHom j : ℕ) : ℝ)
      · rw [h']
      · exact app_eq_of_isEmpty h0 f h' ((congrArg (fun p => p.1.2) h).symm.trans h'))
    (sheetsMap ≫ (PBordFrGamma 3 3).map ι) fun s s' K L T S h t => by
      have h₁ := congrArg (fun g => (g.app K).app L S.toFamily.toTuple)
        ((PBordFrGamma 3 3).map_comp ι s')
      have h' := Cluster.gamma_eq_empty (h.trans h₁.symm)
      refine (key s T t).trans ?_
      refine Eq.trans ?_ (congrArg (fun g => (g.app K).app L
        (S.toFamily.toTuple.gamma ι.hom.toFun)) (f.naturality s'))
      exact app_eq_of_isEmpty h0 f h' ((congrArg (fun p => p.1.2) h).symm.trans h')
  refine ⟨f', hf, fun K => ?_, fun {m' K L} hm T T' h₁ h₂ h₃ => ?_⟩
  · have h (g : PBordFrGamma 3 3 ⟶ R) : sheetsMap ≫ g.app (1 : ℕ) =
        (sheetsMap ≫ (PBordFrGamma 3 3).map ι) ≫ g.app (m + 1 : ℕ) ≫
          R.map (SegalGamma.segalMorphism (m + 1) 0) := by
      rw [← g.naturality, Category.assoc, ← Functor.map_comp_assoc, hι,
        CategoryTheory.Functor.map_id, Category.id_comp]
    refine (congrArg (fun q => q.app K) (h f')).trans (Eq.trans ?_
      (congrArg (fun q => q.app K) (h f)).symm)
    exact congrArg (· ≫ (R.map (SegalGamma.segalMorphism (m + 1) 0)).app K) (hs K)
  let γ : @Quiver.Hom SegalGamma _ m' (m + 1 : ℕ) := SegalGamma.ofFun fun β => (β.castLE hm).succ
  let γ' : @Quiver.Hom SegalGamma _ (m + 1 : ℕ) m' :=
    SegalGamma.ofFun fun β => if h : β < m' then Fin.succ ⟨β, h⟩ else 0
  have hγ : γ ≫ γ' = 𝟙 _ := SegalGamma.hom_ext (Fin.cases rfl fun β => dif_pos β.2)
  let U (T : ((clusters m').obj K).obj L) : ((clusters (m + 1)).obj K).obj L :=
    { bordism := T.bordism.gamma γ.hom.toFun
      side := T.side
      avoids := fun β z hz => by
        obtain ⟨β', -, hz⟩ := (mem_gamma_iff _ _ _ _).1 hz
        exact T.avoids β' z hz
      avoids_outer := fun β z hz => by
        obtain ⟨β', -, hz⟩ := (mem_gamma_iff _ _ _ _).1 hz
        exact T.avoids_outer β' z hz }
  have key (T : ((clusters m').obj K).obj L) : ((f'.app m').app K).app L T.bordism =
      ((R.map γ').app K).app L (((f'.app (m + 1 : ℕ)).app K).app L (U T).bordism) := by
    have h := congrArg (fun q => (q.app K).app L T.bordism) ((PBordFrGamma 3 3).map_comp γ γ')
    rw [hγ, CategoryTheory.Functor.map_id] at h
    exact (congrArg ((f'.app m').app K |>.app L) h).trans
      (congrArg (fun q => (q.app K).app L (U T).bordism) (f'.naturality γ'))
  have h (T : ((clusters (m + 1)).obj K).obj L) := congrArg (fun q => q.app L T) (hf' K)
  rw [key, key]
  refine congrArg _ ((h (U T)).trans (Eq.trans ?_ (h (U T')).symm))
  exact congrArg (fun T => ((f.app (m + 1 : ℕ)).app K).app L (Cluster.bordism T))
    (Cluster.move_congr (fun j => Nat.cast_one) h₁ h₂
      (congrArg (fun p (j : Fin (m + 1)) => ⋃ β, ⋃ (_ : γ.hom.toFun β.succ = j.succ), p β) h₃))

end AdditionalLemmas.CircleCore

end
