import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Transport
import Mathlib.Topology.Connected.PathConnected

/-!
# Spaces made of the same two pieces

Two spaces are covered by two open sets each, the pieces being homeomorphic in pairs, and the two
ways of reading the overlap in the other space have the same abelian loops.  Then the spaces have
the same abelianised fundamental group, compatibly with the pieces.

## Main definitions

* `CutPaste X Y`: the data;
* `CutPaste.Matches`: transports with the same loops in the pieces;
* `classTransport`: the transport with values the classes of loops.

## Main results

* `CutPaste.exists_abelianization_equiv`: the isomorphism of the abelianised groups.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two open covers of two spaces with homeomorphic pieces, overlapping in path connected sets
whose abelian loops do not see the difference of the two identifications. -/
structure CutPaste (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The first piece of the first space. -/
  U₁ : Set X
  /-- The second piece of the first space. -/
  V₁ : Set X
  /-- The first piece of the second space. -/
  U₂ : Set Y
  /-- The second piece of the second space. -/
  V₂ : Set Y
  /-- The pieces are open. -/
  isOpen : IsOpen U₁ ∧ IsOpen V₁ ∧ IsOpen U₂ ∧ IsOpen V₂
  /-- The pieces cover. -/
  cover : U₁ ∪ V₁ = univ ∧ U₂ ∪ V₂ = univ
  /-- The overlaps are path connected. -/
  isPathConnected : IsPathConnected (U₁ ∩ V₁) ∧ IsPathConnected (U₂ ∩ V₂)
  /-- The first pieces agree. -/
  eU : U₁ ≃ₜ U₂
  /-- The second pieces agree. -/
  eV : V₁ ≃ₜ V₂
  /-- The overlap of the first space read in the second. -/
  sameLoops : ∀ {G : Type} [CommGroup G] (σ : PathTransport Y G),
    SameLoops
      (((restrict σ U₂).comap eU).comap ⟨inclusion inter_subset_left, continuous_inclusion _⟩)
      (((restrict σ V₂).comap eV).comap ⟨inclusion inter_subset_right, continuous_inclusion _⟩ :
        PathTransport ↥(U₁ ∩ V₁) G)
  /-- The overlap of the second space read in the first. -/
  sameLoops' : ∀ {G : Type} [CommGroup G] (τ : PathTransport X G),
    SameLoops
      (((restrict τ U₁).comap eU.symm).comap
        ⟨inclusion inter_subset_left, continuous_inclusion _⟩)
      (((restrict τ V₁).comap eV.symm).comap
        ⟨inclusion inter_subset_right, continuous_inclusion _⟩ : PathTransport ↥(U₂ ∩ V₂) G)

namespace CutPaste

variable {G : Type} [CommGroup G] (P : CutPaste X Y)

/-- The same data read from the other space. -/
def symm : CutPaste Y X where
  U₁ := P.U₂
  V₁ := P.V₂
  U₂ := P.U₁
  V₂ := P.V₁
  isOpen := ⟨P.isOpen.2.2.1, P.isOpen.2.2.2, P.isOpen.1, P.isOpen.2.1⟩
  cover := P.cover.symm
  isPathConnected := P.isPathConnected.symm
  eU := P.eU.symm
  eV := P.eV.symm
  sameLoops := P.sameLoops'
  sameLoops' := P.sameLoops

/-- The transports have the same loops in corresponding pieces. -/
def Matches (τ : PathTransport X G) (σ : PathTransport Y G) : Prop :=
  SameLoops (restrict τ P.U₁) ((restrict σ P.U₂).comap P.eU) ∧
    SameLoops (restrict τ P.V₁) ((restrict σ P.V₂).comap P.eV)

/-- Every transport has a partner. -/
theorem exists_matches (σ : PathTransport Y G) : ∃ τ, P.Matches τ σ :=
  exists_glue P.isOpen.1 P.isOpen.2.1 P.cover.1 _ _ (P.sameLoops σ)

/-- The partner is unique up to loops. -/
theorem Matches.sameLoops {τ τ' : PathTransport X G} {σ : PathTransport Y G}
    (h : P.Matches τ σ) (h' : P.Matches τ' σ) : SameLoops τ τ' :=
  sameLoops_of_cover P.isOpen.1 P.isOpen.2.1 P.cover.1 P.isPathConnected.1
    (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

/-- Matching is symmetric. -/
theorem Matches.symm {τ : PathTransport X G} {σ : PathTransport Y G} (h : P.Matches τ σ) :
    P.symm.Matches σ τ := by
  constructor
  · intro a p
    refine Eq.trans ?_ (h.1 _ (p.map P.eU.symm.continuous)).symm
    exact σ.toFun_congr _ _ fun t => congrArg Subtype.val (P.eU.apply_symm_apply (p t)).symm
  · intro a p
    refine Eq.trans ?_ (h.2 _ (p.map P.eV.symm.continuous)).symm
    exact σ.toFun_congr _ _ fun t => congrArg Subtype.val (P.eV.apply_symm_apply (p t)).symm

/-- Matching survives a homomorphism of the values. -/
theorem Matches.map {H : Type} [CommGroup H] {τ : PathTransport X G} {σ : PathTransport Y G}
    (h : P.Matches τ σ) (f : G →* H) : P.Matches (τ.map f) (σ.map f) :=
  ⟨fun x p => congrArg f (h.1 x p), fun x p => congrArg f (h.2 x p)⟩

end CutPaste

variable [PathConnectedSpace X]

/-- The transport whose value on a loop at `x` is its class. -/
def classTransport (x : X) : PathTransport X (Abelianization (FundamentalGroup X x)) :=
  (exists_transport_of_hom x (MonoidHom.id _)).choose

/-- The value of the class transport on a loop at the base point. -/
theorem classTransport_apply (x : X) (p : Path x x) :
    (classTransport x).toFun p =
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) :=
  (exists_transport_of_hom x (MonoidHom.id _)).choose_spec p

variable {G : Type} [CommGroup G]

/-- Every transport is, on loops, a homomorphic image of the class transport. -/
theorem exists_map_classTransport (x : X) (τ : PathTransport X G) :
    ∃ f : Abelianization (FundamentalGroup X x) →* G,
      SameLoops ((classTransport x).map f) τ := by
  let L : FundamentalGroup X x →* G :=
    { toFun := fun γ => τ.loopHom x (MulOpposite.op γ)
      map_one' := map_one (τ.loopHom x)
      map_mul' := fun a b => by
        rw [MulOpposite.op_mul, map_mul, mul_comm] }
  refine ⟨Abelianization.lift L, SameLoops.of_base (x₀ := x) fun p => ?_⟩
  show Abelianization.lift L ((classTransport x).toFun p) = _
  rw [classTransport_apply, Abelianization.lift_apply_of]
  exact τ.loopHom_apply p

/-- A homomorphism on the classes is determined by the loops of its transport. -/
theorem eq_of_sameLoops_map_classTransport {x : X}
    {f f' : Abelianization (FundamentalGroup X x) →* G}
    (h : SameLoops ((classTransport x).map f) ((classTransport x).map f')) : f = f' := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  have := h x p
  change f ((classTransport x).toFun p) = f' ((classTransport x).toFun p) at this
  rw [classTransport_apply] at this
  have hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = γ := by rw [hp]
  rw [hγ] at this
  exact this

/-- **The spaces have the same abelianised group**, compatibly with the pieces. -/
theorem CutPaste.exists_abelianization_equiv [PathConnectedSpace Y] (P : CutPaste X Y) (x : X)
    (y : Y) :
    ∃ α : Abelianization (FundamentalGroup X x) ≃* Abelianization (FundamentalGroup Y y),
      P.Matches ((classTransport x).map α.toMonoidHom) (classTransport y) := by
  obtain ⟨τ, hτ⟩ := P.exists_matches (classTransport y)
  obtain ⟨f, hf⟩ := exists_map_classTransport x τ
  obtain ⟨σ, hσ⟩ := P.symm.exists_matches (classTransport x)
  obtain ⟨f', hf'⟩ := exists_map_classTransport y σ
  have h1 : P.Matches ((classTransport x).map f) (classTransport y) :=
    ⟨(hf.restrict _).trans hτ.1, (hf.restrict _).trans hτ.2⟩
  have h2 : P.symm.Matches ((classTransport y).map f') (classTransport x) :=
    ⟨(hf'.restrict _).trans hσ.1, (hf'.restrict _).trans hσ.2⟩
  have e1 : f'.comp f = MonoidHom.id _ :=
    eq_of_sameLoops_map_classTransport
      (CutPaste.Matches.sameLoops P (h1.map P f') (CutPaste.Matches.symm P.symm h2))
  have e2 : f.comp f' = MonoidHom.id _ :=
    eq_of_sameLoops_map_classTransport
      (CutPaste.Matches.sameLoops P.symm (h2.map P.symm f) (h1.symm P))
  exact ⟨MonoidHom.toMulEquiv f f' e1 e2, h1⟩

/-- In a path connected space covered by two open sets with path connected overlap, each set is
path connected. -/
theorem isPathConnected_of_cover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hc : IsPathConnected (U ∩ V)) : IsPathConnected U := by
  obtain ⟨w, hw, hjoin⟩ := hc
  refine ⟨w, hw.1, fun {u} hu => ?_⟩
  let γ : Path u w := PathConnectedSpace.somePath u w
  suffices ∃ z ∈ U ∩ V, JoinedIn U u z by
    obtain ⟨z, hz, hz'⟩ := this
    exact (((hjoin hz).mono inter_subset_left).trans hz'.symm)
  let S : Set ℝ := {s | s ∈ Icc (0 : ℝ) 1 ∧ γ.extend s ∈ Uᶜ}
  by_cases hS : S.Nonempty
  · have hSc : IsClosed S := isClosed_Icc.inter (hU.isClosed_compl.preimage γ.continuous_extend)
    have hSb : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    have hm : sInf S ∈ S := hSc.csInf_mem hS hSb
    have hpos : 0 < sInf S := by
      refine lt_of_le_of_ne hm.1.1 fun h0 => hm.2 ?_
      rw [← h0, γ.extend_zero]
      exact hu
    have hmV : γ.extend (sInf S) ∈ V := (hUV.symm.subset (mem_univ _)).resolve_left hm.2
    obtain ⟨s, hsV, hs⟩ := Filter.nonempty_of_mem (f := 𝓝[<] (sInf S))
      (Filter.inter_mem
        (mem_nhdsWithin_of_mem_nhds ((hV.preimage γ.continuous_extend).mem_nhds hmV))
        (Ioo_mem_nhdsLT hpos))
    have hin : ∀ r ∈ Icc 0 s, γ.extend r ∈ U := fun r hr => by
      by_contra hrU
      exact absurd (csInf_le hSb ⟨⟨hr.1, by linarith [hr.2, hs.2, hm.1.2]⟩, hrU⟩)
        (by linarith [hr.2, hs.2])
    refine ⟨γ.extend s, ⟨hin s ⟨hs.1.le, le_rfl⟩, hsV⟩, ?_⟩
    refine ⟨⟨⟨fun r => γ.extend (s * r), by fun_prop⟩, by simp, by simp⟩, fun r =>
      hin _ ⟨mul_nonneg hs.1.le r.2.1, mul_le_of_le_one_right hs.1.le r.2.2⟩⟩
  · refine ⟨w, hw, γ, fun t => ?_⟩
    by_contra h
    exact hS ⟨t, t.2, by rwa [γ.extend_apply t.2]⟩

end FiniteTypeFoundations.Regluing

end
