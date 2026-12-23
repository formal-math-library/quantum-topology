import Canon.Lemmas.InfinityCat.CommutativeModules.SegalLegs
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.ChainFactorization.Powers.Segal

/-!
# Powers of diagrams sending marked edges to coCartesian edges

Let `β : O ⊗ N(Fin_*) ⟶ N(Fin_*)` be a partitioning pairing and `M` a set of edges of `O`.  In
the power along `β` of a symmetric monoidal `q` the diagrams that send `M` to coCartesian edges
are closed under pushforward and detected on members, so they form a symmetric monoidal full
part (Lurie, *Higher algebra*, 2.2.5.3: algebras in a symmetric monoidal infinity-category form
one).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.markedPowers`, with `markedPowers.proj`
* `FieldTheoryResults.DefectTriple.isSymmetricMonoidal_markedPowers`
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_markedPowers_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

section Segal

variable {X : SSet.{u}} {p : X ⟶ NFin.{u}} {P : Set (X _⦋0⦌)}

/-- A full subfamily closed under pushforward and detected on members inherits the extension of
coCartesian sections from the leaves of the stars of the `ρ^i`. -/
theorem isStablyExtendable_fullSubfamily (hp : IsCoCartesianFibration p)
    (hP : IsPushforwardClosed p P) {n : ℕ}
    (hdet : ∀ x, p.app _ x = NFin.pt n → (∀ i, ∃ e : X _⦋1⦌, X.δ 1 e = x ∧
      p.app _ e = (NFin.rho n i).edge ∧ IsCoCartesianEdge p e ∧ X.δ 0 e ∈ P) → x ∈ P)
    (h : IsStablyExtendable p (Star.points Star.leaf) Set.univ (Star.rhoMap.{u} n)) :
    IsStablyExtendable ((InfinityCat.fullSubcomplex X P).ι ≫ p) (Star.points Star.leaf) Set.univ
      (Star.rhoMap.{u} n) := by
  intro T T' f hf hfM
  let K := Star.points (Star.leaf.{u} (n := n))
  obtain ⟨F, hF, hFp, hFM⟩ := h T T' (f ≫ (InfinityCat.fullSubcomplex X P).ι)
    (by rw [Category.assoc, hf]) fun e he => isCoCartesianEdge_of_fullSubfamily hp hP (hfM e he)
  have hp' : ∀ {d} (z : (Star.{u} n ⊗ T).obj d),
      p.app d (F.app d z) = (Star.rhoMap n).app d z.1 := fun {d} z =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hFp d) z :)
  have hleaf : ∀ (i : Fin n) (t : T _⦋0⦌), F.app _ (Star.leaf i, t) ∈ P := fun i t => by
    have hm : ((Star.leaf i, t) : (Star.{u} n ⊗ T) _⦋0⦌) ∈ (K.unionProd T').obj _ :=
      (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr (le_iSup (fun j => Subcomplex.ofSimplex (Star.leaf j)) i _
          (Subcomplex.mem_ofSimplex_obj _)))
    refine Set.mem_of_eq_of_mem
      (ConcreteCategory.congr_hom (NatTrans.congr_app hF _) ⟨_, hm⟩) ?_
    exact (vertex_mem_fullSubcomplex_iff _).1 (f.app _ ⟨_, hm⟩).2
  have hP' : ∀ z, F.app _ z ∈ P := fun z => by
    obtain ⟨s, t⟩ := z
    obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective s
    rcases v with _ | ⟨⟨i⟩⟩
    · refine hdet _ ((hp' _).trans (Star.rhoMap_centre n)) fun i =>
        ⟨F.app _ ((Star.rayEdge i).edge, T.σ 0 t), ?_, ?_, hFM _ (Or.inl ⟨trivial, t, rfl⟩), ?_⟩
      · refine (δ_naturality_apply F 1 _).symm.trans (congrArg (F.app _) (Prod.ext ?_ ?_))
        · exact (Star.rayEdge i).src_eq
        · exact δ_comp_σ_succ_apply (i := 0) t
      · exact (hp' _).trans (Star.rhoMap_rayEdge i)
      · refine Set.mem_of_eq_of_mem ((δ_naturality_apply F 0 _).symm.trans
          (congrArg (F.app _) (Prod.ext ?_ ?_))) (hleaf i t)
        · exact (Star.rayEdge i).tgt_eq
        · exact δ_comp_σ_self_apply (i := 0) t
    · exact hleaf i t
  exact ⟨Subcomplex.lift F (range_le_fullSubcomplex F hP'),
    (cancel_mono (InfinityCat.fullSubcomplex X P).ι).1 hF, hFp,
    fun e he => isCoCartesianEdge_fullSubcomplex_ι_comp p P _ (hFM e he)⟩

end Segal

variable {O V K : SSet.{u}} (q : V ⟶ NFin.{u}) (β : O ⊗ K ⟶ NFin.{u}) (M : Set (O _⦋1⦌))

/-- The diagrams that send the marked edges to coCartesian edges. -/
def markedVertices : Set ((powers q β) _⦋0⦌) :=
  {x | ∀ e ∈ M, IsCoCartesianEdge q
    ((powers.eval q β).app _ (e, (powers q β).σ 0 x))}

/-- The part of the power on the diagrams that send the marked edges to coCartesian edges. -/
def markedPowers : (powers q β).Subcomplex :=
  InfinityCat.fullSubcomplex _ (markedVertices q β M)

/-- Its map to `K`. -/
def markedPowers.proj : (markedPowers q β M : SSet.{u}) ⟶ K :=
  (InfinityCat.fullSubcomplex _ (markedVertices q β M)).ι ≫ powers.proj q β

variable {q β M}

/-- The composite of a pair of edges of the variables, first in one and then in the other. -/
theorem isCoCartesianEdge_eval_of_left (hq : InnerFibration q) {e : O _⦋1⦌}
    {f : (powers q β) _⦋1⦌}
    (h₂ : IsCoCartesianEdge q ((powers.eval q β).app _
      (e, (powers q β).σ 0 ((powers q β).δ 1 f))))
    (h₀ : IsCoCartesianEdge q ((powers.eval q β).app _ (O.σ 0 (O.δ 0 e), f))) :
    IsCoCartesianEdge q ((powers.eval q β).app _ (e, f)) := by
  let t : (O ⊗ powers q β) _⦋2⦌ := (O.σ 1 e, (powers q β).σ 0 f)
  have e₁ : (O ⊗ powers q β).δ 1 t = (e, f) :=
    Prod.ext (δ_comp_σ_self_apply (i := 1) e) (δ_comp_σ_succ_apply (i := 0) f)
  rw [← e₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq _ ?_ ?_
  · rw [← δ_naturality_apply]
    refine Eq.mp ?_ h₂
    exact congrArg (fun z => IsCoCartesianEdge q ((powers.eval q β).app _ z))
      (Prod.ext (δ_comp_σ_succ_apply (i := 1) e).symm
        (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) f).symm)
  · rw [← δ_naturality_apply]
    refine Eq.mp ?_ h₀
    exact congrArg (fun z => IsCoCartesianEdge q ((powers.eval q β).app _ z))
      (Prod.ext (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e).symm
        (δ_comp_σ_self_apply (i := 0) f).symm)

/-- The composite of a pair of edges of the variables, in the other order. -/
theorem isCoCartesianEdge_eval_of_right (hq : InnerFibration q) {e : O _⦋1⦌}
    {f : (powers q β) _⦋1⦌}
    (h₂ : IsCoCartesianEdge q ((powers.eval q β).app _ (O.σ 0 (O.δ 1 e), f)))
    (h₀ : IsCoCartesianEdge q ((powers.eval q β).app _
      (e, (powers q β).σ 0 ((powers q β).δ 0 f)))) :
    IsCoCartesianEdge q ((powers.eval q β).app _ (e, f)) := by
  let t : (O ⊗ powers q β) _⦋2⦌ := (O.σ 0 e, (powers q β).σ 1 f)
  have e₁ : (O ⊗ powers q β).δ 1 t = (e, f) :=
    Prod.ext (δ_comp_σ_succ_apply (i := 0) e) (δ_comp_σ_self_apply (i := 1) f)
  rw [← e₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq _ ?_ ?_
  · rw [← δ_naturality_apply]
    refine Eq.mp ?_ h₂
    exact congrArg (fun z => IsCoCartesianEdge q ((powers.eval q β).app _ z))
      (Prod.ext (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e).symm
        (δ_comp_σ_succ_apply (i := 1) f).symm)
  · rw [← δ_naturality_apply]
    refine Eq.mp ?_ h₀
    exact congrArg (fun z => IsCoCartesianEdge q ((powers.eval q β).app _ z))
      (Prod.ext (δ_comp_σ_self_apply (i := 0) e).symm
        (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl f).symm)

/-- The diagrams that send marked edges to coCartesian edges are closed under pushforward. -/
theorem isPushforwardClosed_markedVertices [Quasicategory K] (hq : IsCoCartesianFibration q) :
    IsPushforwardClosed (powers.proj q β) (markedVertices q β M) := by
  intro f hf hx e he
  have hc := (isCoCartesianEdge_powers_iff hq f).1 hf
  have h₁ := isCoCartesianEdge_eval_of_left hq.1 (hx e he) (hc (O.δ 0 e))
  let t : (O ⊗ powers q β) _⦋2⦌ := (O.σ 0 e, (powers q β).σ 1 f)
  have e₀ : (O ⊗ powers q β).δ 0 t =
      (e, (powers q β).σ 0 ((powers q β).δ 0 f)) :=
    Prod.ext (δ_comp_σ_self_apply (i := 0) e)
      (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl f)
  rw [← e₀, δ_naturality_apply]
  refine IsCoCartesianEdge.second_of_triangle hq.1 _ ?_ ?_
  · rw [← δ_naturality_apply]
    refine Eq.mp ?_ (hc (O.δ 1 e))
    exact congrArg (fun z => IsCoCartesianEdge q ((powers.eval q β).app _ z))
      (Prod.ext (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e).symm
        (δ_comp_σ_succ_apply (i := 1) f).symm)
  · rw [← δ_naturality_apply]
    refine Eq.mp ?_ h₁
    exact congrArg (fun z => IsCoCartesianEdge q ((powers.eval q β).app _ z))
      (Prod.ext (δ_comp_σ_succ_apply (i := 0) e).symm (δ_comp_σ_self_apply (i := 1) f).symm)

/-- A diagram sends marked edges to coCartesian edges if its members do. -/
theorem mem_markedVertices_of_members {β : O ⊗ NFin.{u} ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q)
    (hβ : IsPartitionFamily β) {n : ℕ} (x : (powers q β) _⦋0⦌)
    (hx : (powers.proj q β).app _ x = NFin.pt n)
    (h : ∀ i, ∃ f : (powers q β) _⦋1⦌, (powers q β).δ 1 f = x ∧
      (powers.proj q β).app _ f = (NFin.rho n i).edge ∧
      IsCoCartesianEdge (powers.proj q β) f ∧
      (powers q β).δ 0 f ∈ markedVertices q β M) :
    x ∈ markedVertices q β M := by
  intro e he
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  let E := powers.eval q β
  choose f hfx hfρ hfc hfP using h
  obtain ⟨G, hG, hGe⟩ := hβ (O.δ 0 e)
  let a : V _⦋0⦌ := E.app _ (O.δ 1 e, x)
  let b : V _⦋0⦌ := E.app _ (O.δ 0 e, x)
  let c : Fin n → V _⦋0⦌ := fun i => E.app _ (O.δ 0 e, (powers q β).δ 0 (f i))
  have hδ : ∀ {i : Fin 2} (z : (O ⊗ powers q β) _⦋1⦌) (w : (O ⊗ powers q β) _⦋0⦌),
      (O ⊗ powers q β).δ i z = w → V.δ i (E.app _ z) = E.app _ w := fun z w hw =>
    (δ_naturality_apply E _ z).symm.trans (congrArg (E.app _) hw)
  let ed : Edge a b := Edge.mk (E.app _ (e, (powers q β).σ 0 x))
    (hδ _ _ (Prod.ext rfl (δ_comp_σ_succ_apply (i := 0) x)))
    (hδ _ _ (Prod.ext rfl (δ_comp_σ_self_apply (i := 0) x)))
  let g : ∀ i, Edge b (c i) := fun i => Edge.mk (E.app _ (O.σ 0 (O.δ 0 e), f i))
    (hδ _ _ (Prod.ext (δ_comp_σ_succ_apply (i := 0) _) (hfx i)))
    (hδ _ _ (Prod.ext (δ_comp_σ_self_apply (i := 0) _) rfl))
  have hval : ∀ {m : ℕ} (z : (powers q β) _⦋m⦌),
      q.app _ (E.app _ ((SSet.const (O.δ 0 e) : powers q β ⟶ O).app _ z, z)) =
        (nerveMap G).app _ ((powers.proj q β).app _ z) := fun {m} z => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (powers.eval_comp q β) _)
      (((SSet.const (O.δ 0 e) : powers q β ⟶ O).app _ z, z) :
        (O ⊗ powers q β) _⦋m⦌)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hGe _)
      ((powers.proj q β).app _ z)
  obtain ⟨F, hF, hE⟩ := hq.exists_partition (m := (G.obj (FinPtd.of n)).card)
    (k := fun _ : Fin n => (G.obj (FinPtd.of 1)).card)
    (α := fun i => G.map (FinPtd.rho n i)) (hG n).1 (hG n).2
    (fun i => (g i).map q)
    (by
      have h := hval x
      rw [const_app_zero, hx] at h
      exact h.trans (ComposableArrows.ext₀ rfl))
    (fun i => by
      have h := hval ((powers q β).δ 0 (f i))
      rw [const_app_zero, δ_naturality_apply (powers.proj q β), hfρ] at h
      exact h.trans (ComposableArrows.ext₀ rfl))
    fun i => by
      have h := hval (f i)
      rw [const_app_one, hfρ] at h
      exact h.trans (nerveMap_app_mk₁ G (FinPtd.rho n i))
  refine IsCoCartesianEdge.of_pi_lift hc ed hF hE fun i => ?_
  let fe : Edge a (c i) := Edge.mk (E.app _ (e, f i))
    (hδ _ _ (Prod.ext rfl (hfx i))) (hδ _ _ (Prod.ext rfl rfl))
  refine ⟨c i, g i, fe, (isCoCartesianEdge_powers_iff hc _).1 (hfc i) _, rfl,
    ⟨Edge.CompStruct.mk (E.app _ (O.σ 1 e, (powers q β).σ 0 (f i))) ?_ ?_ ?_⟩, ?_⟩
  · refine (δ_naturality_apply E 2 _).symm.trans (congrArg (E.app _) (Prod.ext ?_ ?_))
    · exact δ_comp_σ_succ_apply (i := 1) e
    · exact (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) (f i)).trans
        (congrArg _ (hfx i))
  · exact (δ_naturality_apply E 0 _).symm.trans (congrArg (E.app _) (Prod.ext
      (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e) (δ_comp_σ_self_apply (i := 0) (f i))))
  · exact (δ_naturality_apply E 1 _).symm.trans (congrArg (E.app _) (Prod.ext
      (δ_comp_σ_self_apply (i := 1) e) (δ_comp_σ_succ_apply (i := 0) (f i))))
  · exact isCoCartesianEdge_eval_of_right hc.1
      ((isCoCartesianEdge_powers_iff hc _).1 (hfc i) _) (hfP i e he)

/-- **The diagrams that send marked edges to coCartesian edges form a symmetric monoidal
infinity-category.** -/
theorem isSymmetricMonoidal_markedPowers [Quasicategory O] {β : O ⊗ NFin.{u} ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) (hβ : IsPartitionFamily β) :
    IsSymmetricMonoidal (markedPowers.proj q β M) :=
  have hc := hq.isCoCartesianFibration
  have hP := isPushforwardClosed_markedVertices (β := β) (M := M) hc
  have hp := isCoCartesianFibration_powers (β := β) hc
  isSymmetricMonoidal_of_isStablyExtendable (isCoCartesianFibration_fullSubfamily hp hP) fun n =>
    isStablyExtendable_fullSubfamily hp hP (mem_markedVertices_of_members hq hβ)
      (isStablyExtendable_powers hq hβ n)

/-- Its coCartesian edges are the pointwise ones. -/
theorem isCoCartesianEdge_markedPowers_iff [Quasicategory K] (hq : IsCoCartesianFibration q)
    (e : (markedPowers q β M : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (markedPowers.proj q β M) e ↔
      ∀ o : O _⦋0⦌, IsCoCartesianEdge q ((powers.eval q β).app _ (O.σ 0 o, e.1)) :=
  ⟨fun h => (isCoCartesianEdge_powers_iff hq _).1
      (isCoCartesianEdge_of_fullSubfamily (isCoCartesianFibration_powers hq)
        (isPushforwardClosed_markedVertices hq) h),
    fun h => isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _
      ((isCoCartesianEdge_powers_iff hq _).2 h)⟩

end FieldTheoryResults.DefectTriple

end
