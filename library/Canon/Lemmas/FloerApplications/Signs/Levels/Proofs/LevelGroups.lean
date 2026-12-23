/-
Lemmas only: the groups of all levels as copies of those of a doubly pointed diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.KnotMoves
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Moves

/-!
# The groups of all levels along the diagrams of a knot

Let `M` give a group for every level.  A marked diagram has the groups of `M` with `n` copies
when, in the levels `b` of its further points, its groups are those of `M` tensored with `n`
copies of the group with one generator in each of the levels `0` and `1`: one copy of
`M (b - #s)` for each set `s` of the copies.  Rigid moves keep this, and a doubly pointed diagram
has the groups of its own with no copies.  So, once finger models add one copy, every diagram of a
knot has the groups of one doubly pointed diagram with one copy for each further pair of
basepoints.

## Main definitions

* `FarFloer.Signs.copiedGroup`: the group of a level with copies.
* `FarFloer.Signs.HasLevelGroups`: the property.

## Main results

* `FarFloer.Signs.nonempty_copiedGroup_succ`: one copy more.
* `FarFloer.Signs.exists_hasLevelGroups_zero`: the groups of a doubly pointed diagram.
* `FarFloer.Signs.isKeptByRigidMoves_hasLevelGroups`: moves.
* `FarFloer.Signs.hasLevelGroups_torusDiagram`: the torus diagram of a presentation.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable (M : ℤ → Type) [∀ a, AddCommGroup (M a)]

/-- The group of the level `b` of `M` with `n` copies: one `M (b - #s)` for each set `s` of the
copies. -/
abbrev copiedGroup (n : ℕ) (b : ℤ) : Type := ∀ s : Finset (Fin n), M (b - s.card)

/-- Equal levels have the same group. -/
def levelCongr {a b : ℤ} (h : a = b) : M a ≃+ M b :=
  h ▸ AddEquiv.refl _

/-- With no copies the group of a level is that of `M`. -/
theorem nonempty_copiedGroup_zero (b : ℤ) : Nonempty (copiedGroup M 0 b ≃+ M b) :=
  let _ : Unique (Finset (Fin 0)) := ⟨⟨∅⟩, fun _ => Subsingleton.elim _ _⟩
  ⟨(LinearEquiv.piUnique ℤ fun s : Finset (Fin 0) => M (b - s.card)).toAddEquiv.trans
    (levelCongr M (by simp [Subsingleton.elim (default : Finset (Fin 0)) ∅]))⟩

/-- **One copy more** is the sum of a level and the one below. -/
theorem nonempty_copiedGroup_succ (n : ℕ) (b : ℤ) :
    Nonempty (copiedGroup M (n + 1) b ≃+ copiedGroup M n b × copiedGroup M n (b - 1)) := by
  classical
  let e : Finset (Fin n) ⊕ Finset (Fin n) → Finset (Fin (n + 1)) :=
    Sum.elim (fun s => s.map (Fin.succEmb n)) fun s => insert 0 (s.map (Fin.succEmb n))
  have he : Bijective e := by
    have h0 : ∀ s : Finset (Fin n), (0 : Fin (n + 1)) ∉ s.map (Fin.succEmb n) := fun s => by
      simp [Fin.succ_ne_zero]
    have hi : Injective fun s : Finset (Fin n) => s.map (Fin.succEmb n) := Finset.map_injective _
    refine (Fintype.bijective_iff_injective_and_card e).2 ⟨?_, ?_⟩
    · rintro (s | s) (t | t) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (hi h)
      · exact absurd (h ▸ Finset.mem_insert_self 0 _) (h0 s)
      · exact absurd (h ▸ Finset.mem_insert_self 0 _) (h0 t)
      · refine congrArg Sum.inr (hi ?_)
        have := congrArg (fun u => u.erase 0) h
        simpa [Finset.erase_insert (h0 s), Finset.erase_insert (h0 t)] using this
    · simp only [Fintype.card_sum, Fintype.card_finset, Fintype.card_fin, pow_succ]
      omega
  refine ⟨((LinearEquiv.piCongrLeft ℤ (fun t => M (b - t.card)) (Equiv.ofBijective e he)).symm.trans
    (LinearEquiv.sumPiEquivProdPi ℤ _ _ fun i => M (b - (e i).card))).toAddEquiv.trans
    (AddEquiv.prodCongr
      (AddEquiv.piCongrRight fun s => levelCongr M (by simp [e]))
      (AddEquiv.piCongrRight fun s => levelCongr M ?_))⟩
  simp [e, Finset.card_insert_of_notMem, Fin.succ_ne_zero]
  omega

/-- For all data and a generic path some system and levels give the groups of `M` with `n`
copies. -/
def HasLevelGroups (P : MarkedDiagram) (n : ℕ) : Prop :=
  ∀ A : AnalyticData P.1, A.HoldsForGenericPath fun J =>
    ∃ (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.1.lower))
        (torus (range ∘ P.1.upper))) (L : P.1.Generator → ℤ),
      P.1.IsLevel P.2 L ∧ ∀ b, Nonempty (lineGroup P.1 P.2 o J L b ≃+ copiedGroup M n b)

variable {M}

/-- Levels moved by a constant are levels. -/
theorem isLevel_sub_const {D : PointedDiagram} {z : Finset D.Surface} {L : D.Generator → ℤ}
    (hL : D.IsLevel z L) (κ : ℤ) : D.IsLevel z fun x => L x - κ := fun x y φ c n hw hn => by
  have h := hL x y φ c n hw hn
  simpa using h

/-- A shift of the levels shifts their groups. -/
theorem nonempty_lineGroup_sub_const {D : PointedDiagram} {z : Finset D.Surface}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (L : D.Generator → ℤ) (κ b : ℤ) :
    Nonempty (lineGroup D z o J (fun x => L x - κ) b ≃+ lineGroup D z o J L (b + κ)) := by
  unfold lineGroup
  rw [show {x | L x - κ = b} = {x | L x = b + κ} from
    Set.ext fun x => sub_eq_iff_eq_add]
  exact ⟨AddEquiv.refl _⟩

/-- The same groups of the levels carry the groups of `M`. -/
theorem HasSameLineGroups.hasLevelGroups {P Q : MarkedDiagram} (h : HasSameLineGroups P Q) {n : ℕ}
    (hQ : HasLevelGroups M Q n) : HasLevelGroups M P n := fun A => by
  obtain ⟨A'⟩ := Diag.nonempty_analyticData Q.1
  obtain ⟨Good, Good', hG, hG', hiso⟩ := h A A'
  obtain ⟨J', hJ', o', L', hL', hgroup'⟩ :=
    Grid.exists_and_of_holdsForGenericPath A'.toNearlySymmetricData hG' (hQ A')
  obtain ⟨t, ht, hd, hGood⟩ := hG
  refine ⟨t, ht, hd, fun J hJ => ?_⟩
  obtain ⟨o, L, κ, hL, hgroup⟩ := hiso J.1 J' (hGood J hJ) hJ' o' L' hL'
  exact ⟨o, fun x => L x - κ, isLevel_sub_const hL κ, fun b =>
    ⟨(nonempty_lineGroup_sub_const o J.1 L κ b).some.trans
      ((hgroup b).some.trans (hgroup' b).some)⟩⟩

/-- **A doubly pointed diagram has its own groups** with no copies: its groups for any one
generic path serve all data and generic paths. -/
theorem exists_hasLevelGroups_zero {P : MarkedDiagram} (hR : IsRigid P.1 P.2)
    (A₀ : AnalyticData P.1) :
    A₀.HoldsForGenericPath fun J₀ =>
      ∀ (o₀ : CoherentOrientation {J | A₀.IsPath J} (torus (range ∘ P.1.lower))
          (torus (range ∘ P.1.upper))) (L₀ : P.1.Generator → ℤ), P.1.IsLevel P.2 L₀ →
        HasLevelGroups (fun b => lineGroup P.1 P.2 o₀ J₀ L₀ b) P 0 := by
  have hself := hasSameLineGroups_self P hR
  obtain ⟨Good₁, Good₀, hG₁, hG₀, hiso₀⟩ := hself A₀ A₀
  obtain ⟨t₀, ht₀, hd₀, hGood₀⟩ := hG₀
  refine ⟨t₀, ht₀, hd₀, fun J₀ hJ₀ o₀ L₀ hL₀ A => ?_⟩
  obtain ⟨Good, Good', hG, hG', hiso⟩ := hself A A₀
  obtain ⟨J₁, hJ₁, hJ₁'⟩ :=
    Grid.exists_and_of_holdsForGenericPath A₀.toNearlySymmetricData hG₁ hG'
  obtain ⟨o₁, L₁, κ₁, hL₁, hgroup₁⟩ := hiso₀ J₁ J₀.1 hJ₁ (hGood₀ J₀ hJ₀) o₀ L₀ hL₀
  obtain ⟨t, ht, hd, hGood⟩ := hG
  refine ⟨t, ht, hd, fun J hJ => ?_⟩
  obtain ⟨o, L, κ, hL, hgroup⟩ :=
    hiso J.1 J₁ (hGood J hJ) hJ₁' o₁ _ (isLevel_sub_const hL₁ κ₁)
  exact ⟨o, fun x => L x - κ, isLevel_sub_const hL κ, fun b =>
    ⟨(nonempty_lineGroup_sub_const o J.1 L κ b).some.trans
      ((hgroup b).some.trans ((nonempty_lineGroup_sub_const o₁ J₁ L₁ κ₁ b).some.trans
        ((hgroup₁ b).some.trans
          (nonempty_copiedGroup_zero (fun b => lineGroup P.1 P.2 o₀ J₀.1 L₀ b) b).some.symm)))⟩⟩

/-- **Moves keep the groups of all levels.** -/
theorem isKeptByRigidMoves_hasLevelGroups
    (hends : HasSignedEnds) (hhat : Based.HasHatSignedEnds) :
    IsKeptByRigidMoves (HasLevelGroups M) :=
  isKeptByRigidMoves_of_sameLineGroups (fun _ _ _ h => h.hasLevelGroups) hends hhat

/-- **The torus diagram of a presentation** has the groups of a doubly pointed diagram of the knot
with one copy for each further pair of basepoints. -/
theorem hasLevelGroups_torusDiagram (hmove : IsKeptByRigidMoves (HasLevelGroups M))
    (hdouble : IsDoubledByFingers (HasLevelGroups M))
    (K : Knot.Link (𝓡 3) ThreeSphere 1) (D' : PointedDiagram) (z' : Fin D'.k → D'.Surface)
    (hk' : D'.k = 1) (hK' : D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K)
    (hD' : D'.IsAdmissible) (hform : HasLevelGroups M ⟨D', (Set.finite_range z').toFinset⟩ 0)
    {m : ℕ} {G₀ : _root_.Grid.Diagram (m + 1)} (hG : G₀.Presents K) :
    HasLevelGroups M ⟨Grid.torusDiagram G₀.transpose (Nat.succ_ne_zero m),
      Grid.blackPoints G₀.transpose⟩ m :=
  form_torusDiagram hmove hdouble K D' z' hk' hK' hD' hform hG

end FarFloer.Signs

end
