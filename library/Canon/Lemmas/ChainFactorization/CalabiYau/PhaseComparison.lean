/-
Two-phase maps beside further intervals.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.TagOperator

/-!
# Phases and the comparison maps

Emissions of discs and absorptions by operators pass the comparison maps with the Koszul sign, so
a two-phase map beside further tags is the comparison of the map with the identity of those.

## Main results

* `slotComparison_phaseMap`: further tags in front cost the Koszul sign.
* `slotComparison_phaseMap_left`: further tags behind cost nothing.
-/

universe w u v t

open scoped TensorProduct

namespace ChainFactorization.UnitalExtendedCalabiYau

open IntervalFunctor

variable {Λ : Type u} {ι : Type t} {K : Type w} [CommRing K] {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ}

/-- An emitter passes the comparison maps with the Koszul sign. -/
def Emitter.PassesComparison (c : Emitter Φ lab) : Prop :=
  ∀ (P S : List ι), (P ++ (S ++ c.tags)).Nodup → ∀ {p : ℤ} {x : Φ.obj (P.map lab)},
    x ∈ Φ.deg _ p → ∀ y : Φ.obj (S.map lab),
      Φ.slotComparison lab P (S ++ c.tags) (x ⊗ₜ c.app S y) =
        (p * c.deg).negOnePow • Φ.relabel lab ((P ++ S) ++ c.tags) (P ++ (S ++ c.tags))
          (c.app (P ++ S) (Φ.slotComparison lab P S (x ⊗ₜ y)))

/-- An absorber passes the comparison maps with the Koszul sign. -/
def Absorber.PassesComparison (f : Absorber Φ lab) : Prop :=
  ∀ (P S : List ι), (P ++ (S ++ f.tags)).Nodup → ∀ {p : ℤ} {x : Φ.obj (P.map lab)},
    x ∈ Φ.deg _ p → ∀ y : Φ.obj ((S ++ f.tags).map lab),
      Φ.slotComparison lab P S (x ⊗ₜ f.app S y) =
        (p * f.deg).negOnePow • f.app (P ++ S) (Φ.relabel lab (P ++ (S ++ f.tags))
          ((P ++ S) ++ f.tags) (Φ.slotComparison lab P (S ++ f.tags) (x ⊗ₜ y)))

/-- The emission of a disc passes the comparison maps. -/
theorem Emitter.passesComparison_ofDisc {g : Disc Λ} (hg : g.source = []) (B : List ι)
    (hB : B.map lab = g.target) : (Emitter.ofDisc (Φ := Φ) g hg B hB).PassesComparison := by
  intro P S hN p x hx y
  have hN' : (P ++ (S ++ B)).Nodup := hN
  have hPS : (P ++ (S ++ [])).Nodup := by
    simpa using (List.append_assoc P S B ▸ hN').of_append_left
  show Φ.slotComparison lab P (S ++ B) (x ⊗ₜ Φ.slotAct lab g
      (show ([] : List ι).map lab = g.source from hg.symm) hB S (Φ.relabel lab S (S ++ []) y))
    = (p * g.deg dim).negOnePow • Φ.relabel lab ((P ++ S) ++ B) (P ++ (S ++ B))
      (Φ.slotAct lab g (show ([] : List ι).map lab = g.source from hg.symm) hB (P ++ S)
        (Φ.relabel lab (P ++ S) ((P ++ S) ++ [])
        (Φ.slotComparison lab P S (x ⊗ₜ y))))
  rw [Φ.slotComparison_slotAct hPS hN' hx]
  refine congrArg _ (congrArg _ (congrArg _ ?_))
  have hPS' : (P ++ S).Nodup := by simpa using hPS
  conv_lhs => rw [← Φ.relabel_refl hPS'.of_append_left x]
  rw [Φ.slotComparison_relabel (List.Perm.refl P) (by simp) hPS',
    Φ.relabel_trans (by simp)]

/-- The absorption by an operator passes the comparison maps. -/
theorem Absorber.passesComparison_ofOperator {A : List (Λ × Λ)} {q : ℤ} (f : Φ.Operator A [] q)
    (T : List ι) (hT : T.map lab = A) : (Absorber.ofOperator f T hT).PassesComparison := by
  intro P S hN p x hx y
  subst hT
  have hN' : (P ++ (S ++ T)).Nodup := hN
  show Φ.slotComparison lab P S (x ⊗ₜ Φ.perm _ (f.app _ (Φ.perm _ y))) =
    (p * q).negOnePow • Φ.perm _ (f.app _ (Φ.perm _ (Φ.relabel lab (P ++ (S ++ T))
      ((P ++ S) ++ T) (Φ.slotComparison lab P (S ++ T) (x ⊗ₜ y)))))
  rw [Φ.relabel_eq_ofEq (List.append_assoc P S T).symm hN']
  have eR : ∀ {α β : List (Λ × Λ)} (e : α = β) (y : Φ.obj α),
      Φ.comparison (P.map lab) β (x ⊗ₜ Φ.perm (IntervalPerm.ofEq e) y) =
        Φ.perm (IntervalPerm.ofEq (congrArg (P.map lab ++ ·) e))
          (Φ.comparison (P.map lab) α (x ⊗ₜ y)) := by
    rintro α _ rfl y
    rw [Φ.perm_ofEq_self, Φ.perm_ofEq_self]
  have eα : ∀ {α β : List (Λ × Λ)} (e : α = β) (z : Φ.obj (α ++ T.map lab)),
      f.app β (Φ.perm (IntervalPerm.ofEq (congrArg (· ++ T.map lab) e)) z) =
        Φ.perm (IntervalPerm.ofEq (congrArg (· ++ []) e)) (f.app α z) := by
    rintro α _ rfl z
    rw [Φ.perm_ofEq_self, Φ.perm_ofEq_self]
  simp only [IntervalFunctor.slotComparison, LinearMap.comp_apply]
  rw [eR, f.app_comparison _ _ _ hx]
  erw [eR]
  simp only [LinearMap.map_smul_of_tower, Φ.perm_ofEq_trans]
  congr 1
  rw [← Φ.perm_ofEq_trans (β := (P.map lab ++ S.map lab) ++ T.map lab)
    (show P.map lab ++ (S ++ T).map lab = (P.map lab ++ S.map lab) ++ T.map lab by simp)
    (show (P.map lab ++ S.map lab) ++ T.map lab = (P ++ S).map lab ++ T.map lab by
      rw [List.map_append]), eα List.map_append.symm, Φ.perm_ofEq_trans]
  rfl

open Emitter Absorber

/-- A list of emitters passes the comparison maps. -/
theorem slotComparison_emit : ∀ {cs : List (Emitter Φ lab)}, (∀ c ∈ cs, c.PassesComparison) →
    ∀ {P S : List ι}, (P ++ (S ++ emitted cs)).Nodup → ∀ {p : ℤ} {x : Φ.obj (P.map lab)},
      x ∈ Φ.deg _ p → ∀ y : Φ.obj (S.map lab),
        Φ.slotComparison lab P (S ++ emitted cs) (x ⊗ₜ emit cs S y) =
          (p * Emitter.totalDeg cs).negOnePow • Φ.relabel lab ((P ++ S) ++ emitted cs)
            (P ++ (S ++ emitted cs)) (emit cs (P ++ S) (Φ.slotComparison lab P S (x ⊗ₜ y)))
  | [], _, P, S, hN, p, x, _, y => by
    have hPS : (P ++ S).Nodup := by simpa using hN
    show Φ.slotComparison lab P (S ++ []) (x ⊗ₜ Φ.relabel lab S (S ++ []) y) =
      (p * 0).negOnePow • Φ.relabel lab ((P ++ S) ++ []) (P ++ (S ++ []))
        (Φ.relabel lab (P ++ S) ((P ++ S) ++ []) (Φ.slotComparison lab P S (x ⊗ₜ y)))
    conv_lhs => rw [← Φ.relabel_refl hPS.of_append_left x]
    rw [Φ.slotComparison_relabel (List.Perm.refl P) (by simp) hPS, Φ.relabel_trans (by simp),
      mul_zero, Int.negOnePow_zero, one_smul]
  | c :: cs, h, P, S, hN, p, x, hx, y => by
    have hN' : (P ++ ((S ++ emitted cs) ++ c.tags)).Nodup := by simpa using hN
    have hN'' : (P ++ (S ++ emitted cs)).Nodup :=
      (List.append_assoc P (S ++ emitted cs) c.tags ▸ hN').of_append_left
    have hp : ((P ++ S) ++ emitted cs).Perm (P ++ (S ++ emitted cs)) := by simp
    have hM : (((P ++ S) ++ emitted cs) ++ c.tags).Nodup := by simpa using hN
    rw [emit_cons_apply, emit_cons_apply]
    conv_lhs => rw [← Φ.relabel_refl hN.of_append_left x]
    rw [Φ.slotComparison_relabel (List.Perm.refl P) (by simp) hN',
      h c List.mem_cons_self P _ hN' hx,
      slotComparison_emit (fun c hc => h c (List.mem_cons_of_mem _ hc)) hN'' hx]
    simp only [LinearMap.map_smul_of_tower, smul_smul, ← Int.negOnePow_add]
    rw [c.app_relabel hp hM, Φ.relabel_trans (hp.append_right _),
      Φ.relabel_trans (by simp), Φ.relabel_trans (by simp)]
    congr 2
    simp only [Emitter.totalDeg, List.map_cons, List.sum_cons]
    ring

/-- A list of absorbers passes the comparison maps. -/
theorem slotComparison_absorb : ∀ {fs : List (Absorber Φ lab)}, (∀ f ∈ fs, f.PassesComparison) →
    ∀ {P S : List ι}, (P ++ (S ++ absorbed fs)).Nodup → ∀ {p : ℤ} {x : Φ.obj (P.map lab)},
      x ∈ Φ.deg _ p → ∀ y : Φ.obj ((S ++ absorbed fs).map lab),
        Φ.slotComparison lab P S (x ⊗ₜ absorb fs S y) =
          (p * Absorber.totalDeg fs).negOnePow • absorb fs (P ++ S)
            (Φ.relabel lab (P ++ (S ++ absorbed fs)) ((P ++ S) ++ absorbed fs)
              (Φ.slotComparison lab P (S ++ absorbed fs) (x ⊗ₜ y)))
  | [], _, P, S, hN, p, x, _, y => by
    show Φ.slotComparison lab P S (x ⊗ₜ Φ.relabel lab (S ++ []) S y) =
      (p * 0).negOnePow • Φ.relabel lab ((P ++ S) ++ []) (P ++ S)
        (Φ.relabel lab (P ++ (S ++ [])) ((P ++ S) ++ [])
          (Φ.slotComparison lab P (S ++ []) (x ⊗ₜ y)))
    conv_lhs => rw [← Φ.relabel_refl hN.of_append_left x]
    erw [Φ.slotComparison_relabel (List.Perm.refl P) (by simp) hN, Φ.relabel_trans (by simp)]
    rw [mul_zero, Int.negOnePow_zero, one_smul]
    rfl
  | f :: fs, h, P, S, hN, p, x, hx, y => by
    have hN' : (P ++ ((S ++ f.tags) ++ absorbed fs)).Nodup := by simpa using hN
    have hN'' : (P ++ (S ++ f.tags)).Nodup :=
      (List.append_assoc P (S ++ f.tags) (absorbed fs) ▸ hN').of_append_left
    have hp : (P ++ (S ++ f.tags)).Perm ((P ++ S) ++ f.tags) := by simp
    rw [absorb_cons_apply, absorb_cons_apply, h f List.mem_cons_self P S hN'' hx,
      slotComparison_absorb (fun g hg => h g (List.mem_cons_of_mem _ hg)) hN' hx]
    simp only [LinearMap.map_smul_of_tower, smul_smul, ← Int.negOnePow_add]
    conv_lhs => rw [← Φ.relabel_refl hN.of_append_left x]
    rw [Φ.slotComparison_relabel (List.Perm.refl P) (by simp) hN,
      ← absorb_relabel fs hp (by simpa using hN), Φ.relabel_trans (by simp),
      Φ.relabel_trans (by simp), Φ.relabel_trans (by simp)]
    congr 2
    simp only [Absorber.totalDeg, List.map_cons, List.sum_cons]
    ring

/-- A two-phase map beside further tags in front of it. -/
theorem slotComparison_phaseMap {cs : List (Emitter Φ lab)} {fs : List (Absorber Φ lab)}
    (hc : ∀ c ∈ cs, c.PassesComparison) (hf : ∀ f ∈ fs, f.PassesComparison) {P S T : List ι}
    (h : (S ++ emitted cs).Perm (T ++ absorbed fs)) (hN : (P ++ (S ++ emitted cs)).Nodup) {p : ℤ}
    {x : Φ.obj (P.map lab)} (hx : x ∈ Φ.deg _ p) (y : Φ.obj (S.map lab)) :
    Φ.slotComparison lab P T (x ⊗ₜ phaseMap cs fs S T y) =
      (p * (Emitter.totalDeg cs + Absorber.totalDeg fs)).negOnePow •
        phaseMap cs fs (P ++ S) (P ++ T) (Φ.slotComparison lab P S (x ⊗ₜ y)) := by
  rw [phaseMap_apply, phaseMap_apply,
    slotComparison_absorb hf ((h.append_left P).nodup_iff.1 hN) hx]
  conv_lhs => rw [← Φ.relabel_refl hN.of_append_left x]
  rw [Φ.slotComparison_relabel (List.Perm.refl P) h hN, slotComparison_emit hc hN hx]
  simp only [LinearMap.map_smul_of_tower, smul_smul, ← Int.negOnePow_add]
  rw [Φ.relabel_trans (h.append_left P), Φ.relabel_trans (by simp)]
  congr 2
  ring

/-- A two-phase map beside further tags behind it. -/
theorem slotComparison_phaseMap_left {cs : List (Emitter Φ lab)} {fs : List (Absorber Φ lab)}
    (hc : ∀ c ∈ cs, c.PassesComparison) (hf : ∀ f ∈ fs, f.PassesComparison) {P S T : List ι}
    (h : (S ++ emitted cs).Perm (T ++ absorbed fs)) (hN : (P ++ (S ++ emitted cs)).Nodup)
    {p q : ℤ} {x : Φ.obj (P.map lab)} (hx : x ∈ Φ.deg _ p) {y : Φ.obj (S.map lab)}
    (hy : y ∈ Φ.deg _ q) :
    Φ.slotComparison lab T P (phaseMap cs fs S T y ⊗ₜ x) =
      phaseMap cs fs (S ++ P) (T ++ P) (Φ.slotComparison lab S P (y ⊗ₜ x)) := by
  have hSP : (P ++ S).Nodup := (List.append_assoc P S (emitted cs) ▸ hN).of_append_left
  have hTP : (P ++ T).Nodup :=
    (List.append_assoc P T (absorbed fs) ▸ (h.append_left P).nodup_iff.1 hN).of_append_left
  have hSP' : (S ++ P).Nodup := List.perm_append_comm.nodup_iff.1 hSP
  have hy' : phaseMap cs fs S T y ∈ Φ.deg _ (q + Emitter.totalDeg cs + Absorber.totalDeg fs) :=
    phaseMap_mem hy
  have key := congrArg (Φ.relabel lab (P ++ T) (T ++ P)) (slotComparison_phaseMap hc hf h hN hx y)
  rw [Φ.relabel_slotComparison_swap hTP hx hy', LinearMap.map_smul_of_tower,
    ← phaseMap_relabel (S' := S ++ P) List.perm_append_comm List.perm_append_comm
      (by simpa [List.append_assoc] using h.append_left P) (by simpa using hN),
    Φ.relabel_slotComparison_swap hSP hx hy, LinearMap.map_smul_of_tower, smul_smul,
    ← Int.negOnePow_add] at key
  have hsq := congrArg ((p * (q + Emitter.totalDeg cs + Absorber.totalDeg fs)).negOnePow • ·) key
  simp only [smul_smul, Int.units_mul_self, one_smul, ← Int.negOnePow_add] at hsq
  rw [hsq, Int.negOnePow_even _ ⟨p * (q + Emitter.totalDeg cs + Absorber.totalDeg fs), by ring⟩,
    one_smul]

end ChainFactorization.UnitalExtendedCalabiYau
