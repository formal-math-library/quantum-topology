import Canon.Bridge.Proofs.HigherBord.Families.FramedSmooth
import Canon.Bridge.Proofs.HigherCat.Spaces

/-!
# The comparison of the `Γ`-objects of framed bordisms

Tuples of disjoint framed bordisms restrict to topological simplices as framed families of
bordisms, compatibly with the change of parameters, the selection of intervals and the unions
along maps of pointed sets; so restriction is a map from the `Γ`-object of framed bordisms to the
one induced by the space of framed bordisms over topological simplices.

## Main definitions

* `HigherBord.FramedTuple.toOfDim`: the restriction of a tuple.
* `HigherBord.framedComparison n`: the comparison.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat.Bridge

namespace HigherBord

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- Simplices of the space of framed bordisms with the same families and the same vectors are
equal. -/
theorem framedFamily_ext {σ τ : StructuredFamily (framingStructure n) m k a}
    (h : σ.family = τ.family)
    (hv : ∀ p (hp : p ∈ σ.family.total) (hp' : p ∈ τ.family.total),
      (σ.str : Framing _).vec ⟨p, hp⟩ = (τ.str : Framing _).vec ⟨p, hp'⟩) : σ = τ := by
  obtain ⟨σ, φ⟩ := σ
  obtain ⟨τ, ψ⟩ := τ
  obtain rfl : σ = τ := h
  exact congrArg (Sigma.mk σ) (Framing.ext (funext fun p ↦ hv p.1 p.2 p.2))

/-- The restriction of a tuple of disjoint framed bordisms to the topological simplex. -/
noncomputable def FramedTuple.toOfDim (p : FramedTuple n m k a.len) :
    StructuredFamily (framingStructure n) m k a :=
  FramedParamFamily.topologicalEquiv (p.toFamily.pull (stdIncl a.len))

/-- Restriction commutes with the change of parameters. -/
theorem FramedTuple.toOfDim_spatial (f : a ⟶ b) (p : FramedTuple n m k b.len) :
    FramedTuple.toOfDim (a := a) (p.spatial f.toOrderHom) =
      p.toOfDim.reindex some (fun _ ↦ OrderHom.id) f := by
  rw [toOfDim, toOfDim, ← FramedParamFamily.topologicalEquiv_pull, FramedTuple.toFamily_spatial,
    FramedParamFamily.pull_pull, FramedParamFamily.pull_pull]
  congr 2
  exact ContinuousMap.ext fun s ↦ (stdToExt_map f s).symm

/-- The vector of the framing at a point is read off the graphs. -/
theorem FramedTuple.vec_eq_of_mem {l : ℕ} (p : FramedTuple n m k l)
    (q : p.forget.toFamily.total) {j : Fin n} {β : Fin m} {w : Canon.Bordism.Ambient n}
    (h : ((pointInf q.1, w), stdVector j) ∈ p.1.2 β) : p.vec q j = w :=
  (p.existsUnique_vector q.2 j).unique (p.existsUnique_vector q.2 j).exists.choose_spec ⟨β, h⟩

/-- The underlying family of the restriction is the restriction of the underlying tuple. -/
theorem FramedTuple.toOfDim_family (p : FramedTuple n m k a.len) :
    p.toOfDim.family.toOfDim = p.forget.toOfDim :=
  rfl

/-- Two simplices of the space of bordisms with the same underlying data are equal. -/
theorem bordismFamily_toOfDim_injective {l : ℕ} :
    Function.Injective (BordismFamily.toOfDim (n := n) (m := m) (k := k) (l := l)) := fun _ _ h ↦
  BordismFamily.ext (congrArg BordismFamilyOfDim.intervals h :)
    (congrArg BordismFamilyOfDim.part h :)

/-- Restriction commutes with the selection of intervals. -/
theorem FramedTuple.toOfDim_reindex (g : ∀ i : Fin n, Fin (k' i + 1) →o Fin (k i + 1))
    (p : FramedTuple n m k a.len) :
    FramedTuple.toOfDim (a := a) (p.reindex g) = p.toOfDim.reindex some g (𝟙 a) := by
  refine framedFamily_ext (bordismFamily_toOfDim_injective ?_) fun q hq hq' ↦ funext fun j ↦ ?_
  · refine (FramedTuple.toOfDim_family (p.reindex g)).trans ?_
    rw [StableStrTuple.forget_reindex]
    exact p.forget.toOfDim_reindex g
  · obtain ⟨β, hβ⟩ := ((FramedTuple.existsUnique_vector (p.reindex g)
      (FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) hq) j).exists.choose_spec)
    obtain ⟨hβ, -⟩ := hβ
    have hbase := (p.toOfDim.family.isOpenPullback_reindex some g (𝟙 a) q hq').1
    rw [TopologicalSimplex.map_id] at hbase
    refine ((p.vec_eq_of_mem ⟨_, FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len)
      (p := q) hbase⟩ hβ).symm.trans ?_)
    show p.vec _ j = p.vec _ j
    congr 1
    refine Subtype.ext (Prod.ext rfl ?_)
    show stdToExt q.2 = stdToExt (TopologicalSimplex.map (𝟙 a) q.2)
    rw [TopologicalSimplex.map_id]
    rfl

/-- Restriction commutes with the unions along maps of pointed sets. -/
theorem FramedTuple.toOfDim_gamma (f : Fin (m + 1) → Fin (m' + 1))
    (φ : Fin m → Option (Fin m')) (hφ : ∀ β j, φ β = some j ↔ f β.succ = j.succ)
    (p : FramedTuple n m k a.len) :
    FramedTuple.toOfDim (a := a) (p.gamma f) =
      p.toOfDim.reindex φ (fun _ ↦ OrderHom.id) (𝟙 a) := by
  refine framedFamily_ext (bordismFamily_toOfDim_injective ?_) fun q hq hq' ↦ funext fun j ↦ ?_
  · refine (FramedTuple.toOfDim_family (p.gamma f)).trans ?_
    rw [StableStrTuple.forget_gamma]
    exact p.forget.toOfDim_gamma f φ hφ
  · obtain ⟨γ, hγ⟩ := ((FramedTuple.existsUnique_vector (p.gamma f)
      (FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) hq) j).exists.choose_spec)
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hγ
    obtain ⟨-, hβ⟩ := mem_iUnion.1 hβ
    have hbase := (p.toOfDim.family.isOpenPullback_reindex φ (fun _ ↦ OrderHom.id) (𝟙 a) q hq').1
    rw [TopologicalSimplex.map_id] at hbase
    refine ((p.vec_eq_of_mem ⟨_, FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len)
      (p := q) hbase⟩ hβ).symm.trans ?_)
    show p.vec _ j = p.vec _ j
    congr 1
    refine Subtype.ext (Prod.ext rfl ?_)
    show stdToExt q.2 = stdToExt (TopologicalSimplex.map (𝟙 a) q.2)
    rw [TopologicalSimplex.map_id]
    rfl

/-- The restriction to topological simplices of tuples of disjoint framed bordisms, at a
level. -/
noncomputable def framedRestrict (n m : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((PBordFrGamma n n).obj m).obj K ⟶ (Canon.PBordFr n).obj (⟨m⟩, K) where
  app L := ↾fun p ↦ FramedTuple.toOfDim (a := L.unop) p
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun p ↦ FramedTuple.toOfDim_spatial f.unop p

/-- Restriction to topological simplices, natural in the intervals and in the pointed sets. -/
noncomputable def framedComparison (n : ℕ) :
    PBordFrGamma n n ⟶ ofGammaSpace (Canon.PBordFr n) where
  app m :=
    { app := fun K ↦ framedRestrict n m K
      naturality := fun _ _ g ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        FramedTuple.toOfDim_reindex (fun i ↦ (g.unop i).toOrderHom) p }
  naturality _ _ f := NatTrans.ext <| funext fun _ ↦ SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun p ↦
      FramedTuple.toOfDim_gamma f.hom.toFun (fun i ↦ finSuccEquiv _ (f.hom.toFun i.succ))
        (fun β j ↦ by rw [← (finSuccEquiv _).symm.injective.eq_iff, Equiv.symm_apply_apply,
          finSuccEquiv_symm_some]) p

end HigherBord
