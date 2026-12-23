import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Pairing

/-!
# The injections and the pairing of naive homotopy groups

The pairing `π̂_{k₁}X¹ × ⋯ × π̂_{kᵣ}Xʳ → π̂_{k₁ + ⋯ + kᵣ}Z` of a multimorphism and an injection
`φ : ℕ × {1, …, r} → ℕ` respects the action of the injection monoid: injections act on the values
through `φ`, and on the arguments through the blocks.

## Main results

* `ComplementaryLemmas.Multimorphism.injectionRep_pairing`
* `ComplementaryLemmas.Multimorphism.pairing_injectionRep`
-/

open OnePoint SymmetricSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas.Multimorphism

variable {r : ℕ} {X : Fin r → SymmetricSpectrum.{u}} {Z : SymmetricSpectrum.{u}}
  (b : Multimorphism X Z) (φ : ℕ × Fin r ↪ ℕ) {k : Fin r → ℤ}

/-- Families of classes are those of families of loops. -/
theorem exists_cls_eq_family (x : ∀ i, (X i).naiveHomotopyGroup (k i)) :
    ∃ p : ∀ i, LoopRep (X i) (k i), (fun i => (p i).cls) = x :=
  ⟨fun i => (LoopRep.exists_cls_eq (x i)).choose,
    funext fun i => (LoopRep.exists_cls_eq (x i)).choose_spec.2.2⟩

/-- An injection acts on the values of the pairing by composition. -/
theorem injectionRep_pairing (g : InjectionMonoid) (x : ∀ i, (X i).naiveHomotopyGroup (k i)) :
    injectionRep Z _ g (b.pairing φ k x) = b.pairing (φ.trans g.toEmbedding) k x := by
  obtain ⟨p, rfl⟩ := exists_cls_eq_family x
  obtain ⟨f, hf⟩ := exists_admissible φ fun i => (p i).level
  rw [b.pairing_cls φ p f hf, b.pairing_cls (φ.trans g.toEmbedding) p (g * f) fun i a =>
    congrArg g.1 (hf i a), map_smul, ← Module.End.mul_apply, ← map_mul]

/-- There is an injection that puts blocks of lengths `dᵢ` one behind the other. -/
theorem exists_blockEmbedding (d : Fin r → ℕ) :
    ∃ ψ : ℕ × Fin r ↪ ℕ, ∀ i (a : Fin (d i)), ψ (a, i) = (finSigmaFinEquiv ⟨i, a⟩ : Fin _) := by
  refine ⟨⟨fun p => if h : p.1 < d p.2 then (finSigmaFinEquiv ⟨p.2, ⟨p.1, h⟩⟩ : Fin (∑ i, d i))
    else ∑ i, d i + Nat.pair p.1 p.2, ?_⟩, fun i a => dif_pos a.2⟩
  rintro ⟨a, i⟩ ⟨a', i'⟩ h
  dsimp only at h
  split_ifs at h with h₁ h₂ h₂
  · have h := finSigmaFinEquiv.injective (Fin.ext h)
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact congrArg (fun a : ℕ => (a, i)) (congrArg Fin.val (eq_of_heq h))
  · have := (finSigmaFinEquiv (n := d) ⟨i, ⟨a, h₁⟩⟩).2
    omega
  · have := (finSigmaFinEquiv (n := d) ⟨i', ⟨a', h₂⟩⟩).2
    omega
  · obtain ⟨rfl, h'⟩ := Nat.pair_eq_pair.1 (Nat.add_left_cancel h)
    exact congrArg (fun i => (a, i)) (Fin.ext h')

/-- The product of suspensions, by an injection that puts each block to its place. -/
theorem smul_cls_mulRep_stab (p : ∀ i, LoopRep (X i) (k i)) (m : Fin r → ℕ) (β : InjectionMonoid)
    (hβ : ∀ i (a : Fin (p i).level), β.1 (finSigmaFinEquiv (n := fun i => (p i).level) ⟨i, a⟩) =
      (finSigmaFinEquiv (n := fun i => (p i).level + m i) ⟨i, Fin.castAdd (m i) a⟩ : Fin _)) :
    (pairingSign (fun i => (p i).level + m i) k : ℤ) •
        (b.mulRep fun i => (p i).stab (m i)).cls =
      (pairingSign (fun i => (p i).level) k : ℤ) • injectionRep Z _ β (b.mulRep p).cls := by
  obtain ⟨ψ, hψ⟩ := exists_blockEmbedding fun i => (p i).level + m i
  have h₁ := b.pairing_cls ψ (fun i => (p i).stab (m i)) 1 fun i a => (hψ i a).symm
  have h₂ := b.pairing_cls ψ p β fun i a => (hβ i a).trans (hψ i (Fin.castAdd (m i) a)).symm
  simp only [LoopRep.cls_stab, map_one, Module.End.one_apply] at h₁
  exact h₁.symm.trans h₂

/-- The product of loops with permuted levels. -/
theorem mulRep_perm (p : ∀ i, LoopRep (X i) (k i)) (g : ∀ i, Equiv.Perm (Fin (p i).level)) :
    (b.mulRep fun i => (p i).perm (g i)) =
      (b.mulRep p).perm ((blocks (fun i => (p i).level) rfl).permCongr
        (Equiv.sigmaCongrRight g)) :=
  congrArg (fun q => (b.mulRep p).withLoop q) (GenLoop.ext _ _ fun _ =>
    b.map_act (fun i => (p i).level) _ rfl _ g)

/-- The sign of a permutation of the elements of each block. -/
theorem sign_sigmaCongrRight {d : Fin r → ℕ} (g : ∀ i, Equiv.Perm (Fin (d i))) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight g) = ∏ i, Equiv.Perm.sign (g i) := by
  refine DFunLike.congr_fun (MonoidHom.pi_ext
    (f := Equiv.Perm.sign.comp (Equiv.Perm.sigmaCongrRightHom _))
    (g := ⟨⟨fun g => ∏ i, Equiv.Perm.sign (g i), by simp⟩, fun g h => by
      simp [Finset.prod_mul_distrib]⟩) fun i σ => ?_) g
  have h : ∏ j, Equiv.Perm.sign ((Pi.mulSingle i σ : ∀ i, Equiv.Perm (Fin (d i))) j) =
      Equiv.Perm.sign σ :=
    (Finset.prod_eq_single i (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, map_one])
      fun h => (h (Finset.mem_univ i)).elim).trans (by rw [Pi.mulSingle_eq_same])
  refine Eq.trans ?_ h.symm
  refine (Equiv.Perm.sign_bij (f := σ) (fun x _ => (⟨i, x⟩ : Σ i, Fin (d i))) (fun x _ _ => ?_)
    (fun x y _ _ h => ?_) fun y hy => ?_).symm
  · exact congrArg (Sigma.mk i) (by rw [Pi.mulSingle_eq_same])
  · exact eq_of_heq (Sigma.mk.inj h).2
  · obtain ⟨j, y⟩ := y
    have h' : (⟨j, (Pi.mulSingle i σ : ∀ i, Equiv.Perm (Fin (d i))) j y⟩ : Σ i, Fin (d i)) ≠
      ⟨j, y⟩ := hy
    obtain rfl : j = i := by
      by_contra hj
      rw [Pi.mulSingle_eq_of_ne hj] at h'
      exact h' rfl
    rw [Pi.mulSingle_eq_same] at h'
    exact ⟨y, fun h => h' (congrArg _ h), rfl⟩

/-- Injections act on the arguments of the pairing through the blocks. -/
theorem pairing_injectionRep (h : Fin r → InjectionMonoid) (φ' : ℕ × Fin r ↪ ℕ)
    (hφ : ∀ a i, φ' (a, i) = φ ((h i).1 a, i)) (x : ∀ i, (X i).naiveHomotopyGroup (k i)) :
    b.pairing φ k (fun i => injectionRep (X i) (k i) (h i) (x i)) = b.pairing φ' k x := by
  obtain ⟨p, rfl⟩ := exists_cls_eq_family x
  choose m g hg using fun i => LoopRep.exists_agrees (h i) (p i).level
  have hx : (fun i => injectionRep (X i) (k i) (h i) (p i).cls) = fun i =>
      ((Equiv.Perm.sign (g i) : ℤˣ) : ℤ) • (((p i).stab (m i)).perm (g i)).cls := funext fun i =>
    injectionRep_cls (h i) (p i) (m i) (g i) fun j => hg i (Fin.castAdd (m i) j) j.2
  -- the permutation of the places of all blocks, and the injections that extend it
  let G : Equiv.Perm (Fin (∑ i, ((p i).level + m i))) :=
    (blocks (fun i => (p i).level + m i) rfl).permCongr (Equiv.sigmaCongrRight g)
  obtain ⟨G', hG'⟩ := exists_injectionMonoid (fun j => (G j : ℕ))
    (Fin.val_injective.comp G.injective)
  obtain ⟨β, hβ⟩ := exists_injectionMonoid (fun j => (blockInsert (fun i => (p i).level) m rfl rfl
    (Fin.castAdd _ j) : ℕ)) (Fin.val_injective.comp
      ((Equiv.injective _).comp (Fin.castAdd_injective _ _)))
  have hβ' (i) (a : Fin (p i).level) :
      β.1 (finSigmaFinEquiv (n := fun i => (p i).level) ⟨i, a⟩) =
        (finSigmaFinEquiv (n := fun i => (p i).level + m i) ⟨i, Fin.castAdd (m i) a⟩ : Fin _) :=
    (hβ _).trans (blockInsert_castAdd (fun i => (p i).level) m rfl rfl i a)
  obtain ⟨f, hf⟩ := exists_admissible φ fun i => (p i).level + m i
  have h₁ := b.pairing_cls φ (fun i => ((p i).stab (m i)).perm (g i)) f hf
  have h₂ := congrArg LoopRep.cls (b.mulRep_perm (fun i => (p i).stab (m i)) g)
  have h₃ := (b.mulRep fun i => (p i).stab (m i)).cls_perm G G' hG'
  have h₄ := b.smul_cls_mulRep_stab p m β hβ'
  have h₅ := b.pairing_cls φ' p (f * (G' * β)) fun i a => by
    have e : G (finSigmaFinEquiv ⟨i, Fin.castAdd (m i) a⟩) =
        finSigmaFinEquiv ⟨i, g i (Fin.castAdd (m i) a)⟩ :=
      congrArg (fun q => finSigmaFinEquiv (Equiv.sigmaCongrRight g q))
        (Equiv.symm_apply_apply (blocks (fun i => (p i).level + m i) rfl) _)
    refine (congrArg f.1 ((congrArg G'.1 (hβ' i a)).trans ((hG' _).trans
      (congrArg Fin.val e)))).trans ((hf i _).trans ?_)
    rw [hφ]
    exact congrArg (fun a => φ (a, i)) (hg i (Fin.castAdd (m i) a) a.2)
  have hs : ∏ i, ((Equiv.Perm.sign (g i) : ℤˣ) : ℤ) = ((Equiv.Perm.sign G : ℤˣ) : ℤ) := by
    rw [Equiv.Perm.sign_permCongr, sign_sigmaCongrRight, Units.coe_prod]
  have key : ((Equiv.Perm.sign G : ℤˣ) : ℤ) •
      (pairingSign (fun i => (p i).level + m i) k : ℤ) • injectionRep Z _ f
        (((Equiv.Perm.sign G : ℤˣ) : ℤ) • injectionRep Z _ G'
          (b.mulRep fun i => (p i).stab (m i)).cls) =
      (pairingSign (fun i => (p i).level) k : ℤ) •
        injectionRep Z _ (f * (G' * β)) (b.mulRep p).cls := by
    rw [LinearMap.map_smul, smul_comm (pairingSign (fun i => (p i).level + m i) k : ℤ), smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, ← LinearMap.map_smul,
      ← LinearMap.map_smul, h₄, LinearMap.map_smul, LinearMap.map_smul, map_mul, map_mul,
      Module.End.mul_apply, Module.End.mul_apply]
  rw [hx, (b.pairing φ k).map_smul_univ, h₅, hs, h₁]
  refine Eq.trans ?_ key
  exact congrArg (fun y => ((Equiv.Perm.sign G : ℤˣ) : ℤ) •
    (pairingSign (fun i => (p i).level + m i) k : ℤ) • injectionRep Z _ f y) (h₂.trans h₃)

end ComplementaryLemmas.Multimorphism
