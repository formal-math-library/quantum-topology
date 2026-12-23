/-
Maps given by an emission phase followed by an absorption phase.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.Phases

/-!
# Two-phase maps

`phaseMap cs fs S T` starts at the tags `S`, lets the emitters `cs` act, reorders, lets the
absorbers `fs` act and ends at the tags `T`.  Such maps compose with the Koszul sign, and a change
of a few operations is a change of a two-phase map in the middle.

## Main results

* `phaseMap_congr`: reordering within the two phases.
* `phaseMap_append`: local form of a two-phase map.
* `phaseMap_phaseMap`: the composite of two two-phase maps.
-/

universe w u v t

open scoped TensorProduct

namespace ChainFactorization.UnitalExtendedCalabiYau

variable {Λ : Type u} {ι : Type t} {K : Type w} [CommRing K] {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ}

open Emitter Absorber

/-- The first part of a list of emitters acts after the second. -/
theorem Emitter.emit_append : ∀ (cs cs' : List (Emitter Φ lab)) {S : List ι},
    (S ++ emitted (cs ++ cs')).Nodup → ∀ x : Φ.obj (S.map lab),
      emit (cs ++ cs') S x = Φ.relabel lab ((S ++ emitted cs') ++ emitted cs)
        (S ++ emitted (cs ++ cs')) (emit cs (S ++ emitted cs') (emit cs' S x))
  | [], cs', S, hN, x => by
    show emit cs' S x = Φ.relabel lab ((S ++ emitted cs') ++ []) (S ++ emitted cs')
      (Φ.relabel lab (S ++ emitted cs') ((S ++ emitted cs') ++ []) (emit cs' S x))
    rw [Φ.relabel_trans (by simp), Φ.relabel_refl (by simpa using hN)]
  | c :: cs, cs', S, hN, x => by
    have hN' : ((S ++ emitted (cs ++ cs')) ++ c.tags).Nodup := by simpa using hN
    have hp : ((S ++ emitted cs') ++ emitted cs).Perm (S ++ emitted (cs ++ cs')) := by
      simp [emitted_append]
    have hN'' := (hp.append_right c.tags).nodup_iff.2 hN'
    show emit (c :: (cs ++ cs')) S x = _
    rw [emit_cons_apply, emit_cons_apply, emit_append cs cs' hN'.of_append_left,
      c.app_relabel hp hN'', Φ.relabel_trans (hp.append_right _), Φ.relabel_trans (by simp)]
    rfl

/-- The first part of a list of absorbers acts after the second. -/
theorem Absorber.absorb_append : ∀ (fs fs' : List (Absorber Φ lab)) {S : List ι},
    (S ++ absorbed (fs ++ fs')).Nodup → ∀ x : Φ.obj ((S ++ absorbed (fs ++ fs')).map lab),
      absorb (fs ++ fs') S x = absorb fs S (absorb fs' (S ++ absorbed fs)
        (Φ.relabel lab (S ++ absorbed (fs ++ fs')) ((S ++ absorbed fs) ++ absorbed fs') x))
  | [], fs', S, hN, x => by
    show absorb fs' S x = Φ.relabel lab (S ++ []) S (absorb fs' (S ++ [])
      (Φ.relabel lab (S ++ absorbed fs') ((S ++ []) ++ absorbed fs') x))
    have hS : S.Nodup := hN.of_append_left
    erw [absorb_relabel fs' (by simp) (by simpa using hN)]
    rw [Φ.relabel_trans (by simp), Φ.relabel_refl hS]
  | f :: fs, fs', S, hN, x => by
    have hN' : ((S ++ f.tags) ++ absorbed (fs ++ fs')).Nodup := by simpa using hN
    have hp : (((S ++ f.tags) ++ absorbed fs) ++ absorbed fs').Nodup := by
      simpa [absorbed_append] using hN'
    show absorb (f :: (fs ++ fs')) S x = _
    rw [absorb_cons_apply, absorb_cons_apply, absorb_append fs fs' hN',
      Φ.relabel_trans (by simp)]
    refine congrArg _ (congrArg _ ?_)
    erw [← absorb_relabel fs' (T := (S ++ f.tags) ++ absorbed fs) (by simp)
      (by simpa [absorbed_append] using hN), Φ.relabel_trans (by simp [absorbed_append])]
    rfl

/-- Emit, reorder, absorb. -/
noncomputable def phaseMap (cs : List (Emitter Φ lab)) (fs : List (Absorber Φ lab))
    (S T : List ι) : Φ.obj (S.map lab) →ₗ[K] Φ.obj (T.map lab) :=
  absorb fs T ∘ₗ Φ.relabel lab (S ++ emitted cs) (T ++ absorbed fs) ∘ₗ emit cs S

/-- A two-phase map at an element. -/
theorem phaseMap_apply (cs : List (Emitter Φ lab)) (fs : List (Absorber Φ lab))
    (S T : List ι) (x : Φ.obj (S.map lab)) : phaseMap cs fs S T x =
      absorb fs T (Φ.relabel lab (S ++ emitted cs) (T ++ absorbed fs) (emit cs S x)) := rfl

/-- A two-phase map raises the degree by the degrees of both phases. -/
theorem phaseMap_mem {cs : List (Emitter Φ lab)} {fs : List (Absorber Φ lab)} {S T : List ι}
    {p : ℤ} {x : Φ.obj (S.map lab)} (hx : x ∈ Φ.deg _ p) :
    phaseMap cs fs S T x ∈ Φ.deg _ (p + Emitter.totalDeg cs + Absorber.totalDeg fs) :=
  absorb_mem fs (Φ.relabel_mem (emit_mem cs hx))

/-- A phase map without operations is the reordering. -/
theorem phaseMap_nil {S T : List ι} (x : Φ.obj (S.map lab)) :
    phaseMap ([] : List (Emitter Φ lab)) [] S T x = Φ.relabel lab S T x := by
  show Φ.relabel lab (T ++ []) T (Φ.relabel lab (S ++ []) (T ++ [])
    (Φ.relabel lab S (S ++ []) x)) = _
  by_cases h : S.Perm T
  · rw [Φ.relabel_trans (by simpa using h), Φ.relabel_trans (by simp)]
  · rw [Φ.relabel_of_not (S := S) (T := T) fun H => h H.1,
      Φ.relabel_of_not (S := S ++ []) (T := T ++ []) fun H => h (by simpa using H.1)]
    simp

/-- Two-phase maps commute with reordering the tags at both ends. -/
theorem phaseMap_relabel {cs : List (Emitter Φ lab)} {fs : List (Absorber Φ lab)}
    {S S' T T' : List ι} (hS : S.Perm S') (hT : T.Perm T')
    (h : (S ++ emitted cs).Perm (T ++ absorbed fs)) (hN : (S ++ emitted cs).Nodup)
    (x : Φ.obj (S.map lab)) :
    phaseMap cs fs S' T' (Φ.relabel lab S S' x) = Φ.relabel lab T T' (phaseMap cs fs S T x) := by
  rw [phaseMap_apply, phaseMap_apply, emit_relabel cs hS hN, Φ.relabel_trans (hS.append_right _),
    ← absorb_relabel fs hT (h.nodup_iff.1 hN), Φ.relabel_trans h]

/-- Reordering within the phases. -/
theorem phaseMap_congr {cs cs' : List (Emitter Φ lab)} {fs fs' : List (Absorber Φ lab)}
    {e e' : ℤ} (hc : EmitsLike cs e cs') (hf : AbsorbsLike fs e' fs') {S T : List ι}
    (h : (S ++ emitted cs).Perm (T ++ absorbed fs)) (hN : (S ++ emitted cs).Nodup) :
    phaseMap cs fs S T = (e + e').negOnePow • phaseMap cs' fs' S T := by
  ext x
  have h' : (S ++ emitted cs').Perm (T ++ absorbed fs') :=
    ((hc.1.append_left S).symm.trans h).trans (hf.1.append_left T)
  rw [LinearMap.smul_apply, phaseMap_apply, phaseMap_apply, hf.2 T (h.nodup_iff.1 hN),
    Φ.relabel_trans h, ← Φ.relabel_trans (T := S ++ emitted cs') (hc.1.append_left S),
    hc.2 S hN, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_smul,
    ← Int.negOnePow_add, add_comm]

/-- The last emitters and the first absorbers form a two-phase map in the middle. -/
theorem phaseMap_append {cs₁ cs : List (Emitter Φ lab)} {fs fs₁ : List (Absorber Φ lab)}
    {S T : List ι} (h : (S ++ emitted (cs₁ ++ cs)).Perm (T ++ absorbed (fs ++ fs₁)))
    (hN : (S ++ emitted (cs₁ ++ cs)).Nodup) (x : Φ.obj (S.map lab)) :
    phaseMap (cs₁ ++ cs) (fs ++ fs₁) S T x =
      absorb fs T (phaseMap cs₁ fs₁ (S ++ emitted cs) (T ++ absorbed fs) (emit cs S x)) := by
  have hp : ((S ++ emitted cs) ++ emitted cs₁).Perm (S ++ emitted (cs₁ ++ cs)) := by
    simp [emitted_append]
  rw [phaseMap_apply, phaseMap_apply, absorb_append fs fs₁ (h.nodup_iff.1 hN),
    emit_append cs₁ cs hN,
    Φ.relabel_trans h, Φ.relabel_trans hp]

/-- The composite of two two-phase maps. -/
theorem phaseMap_phaseMap {cs cs' : List (Emitter Φ lab)} {fs fs' : List (Absorber Φ lab)}
    (hpass : ∀ c ∈ cs', ∀ f ∈ fs, c.PassesAbsorber f) {S T U : List ι}
    (h : (S ++ emitted cs).Perm (T ++ absorbed fs))
    (h' : (T ++ emitted cs').Perm (U ++ absorbed fs'))
    (hN : ((S ++ emitted cs) ++ emitted cs').Nodup) (x : Φ.obj (S.map lab)) :
    phaseMap cs' fs' T U (phaseMap cs fs S T x) =
      (Emitter.totalDeg cs' * Absorber.totalDeg fs).negOnePow •
        phaseMap (cs' ++ cs) (fs' ++ fs) S U x := by
  classical
  have hp : ((T ++ absorbed fs) ++ emitted cs').Nodup := (h.append_right _).nodup_iff.1 hN
  have hq : ((T ++ absorbed fs) ++ emitted cs').Perm ((T ++ emitted cs') ++ absorbed fs) :=
    List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
  have hN' : (S ++ emitted (cs' ++ cs)).Nodup := by simpa [emitted_append] using hN
  have hall : (S ++ emitted (cs' ++ cs)).Perm (U ++ absorbed (fs' ++ fs)) :=
    List.perm_iff_count.2 fun a => by
      have h₁ := h.count_eq a
      have h₂ := h'.count_eq a
      simp only [emitted_append, absorbed_append, List.count_append] at h₁ h₂ ⊢
      omega
  rw [phaseMap_apply, phaseMap_apply, emit_absorb fs hpass hp, phaseMap_apply,
    LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  congr 1
  rw [absorb_append fs' fs (hall.nodup_iff.1 hN'), emit_append cs' cs hN',
    ← absorb_relabel fs h' (hq.nodup_iff.1 hp), Φ.relabel_trans hq,
    emit_relabel cs' h hN, Φ.relabel_trans (h.append_right _), Φ.relabel_trans hall,
    Φ.relabel_trans (by simp [emitted_append])]

/-- A local change of the last emitters and first absorbers. -/
theorem phaseMap_local {cs₁ cs₂ cs : List (Emitter Φ lab)} {fs fs₁ fs₂ : List (Absorber Φ lab)}
    {S T : List ι} {e : ℤ} (h : (S ++ emitted (cs₁ ++ cs)).Perm (T ++ absorbed (fs ++ fs₁)))
    (hN : (S ++ emitted (cs₁ ++ cs)).Nodup)
    (h' : (S ++ emitted (cs₂ ++ cs)).Perm (T ++ absorbed (fs ++ fs₂)))
    (hN' : (S ++ emitted (cs₂ ++ cs)).Nodup)
    (hloc : phaseMap cs₁ fs₁ (S ++ emitted cs) (T ++ absorbed fs) =
      e.negOnePow • phaseMap cs₂ fs₂ (S ++ emitted cs) (T ++ absorbed fs)) :
    phaseMap (cs₁ ++ cs) (fs ++ fs₁) S T = e.negOnePow • phaseMap (cs₂ ++ cs) (fs ++ fs₂) S T := by
  ext x
  rw [LinearMap.smul_apply, phaseMap_append h hN, phaseMap_append h' hN', hloc,
    LinearMap.smul_apply, LinearMap.map_smul_of_tower]

/-- A chain map up to the sign of its degree. -/
def Emitter.IsClosed (c : Emitter Φ lab) : Prop :=
  ∀ (S : List ι) (x : Φ.obj (S.map lab)),
    Φ.d _ (c.app S x) = c.deg.negOnePow • c.app S (Φ.d _ x)

/-- A disc without boundary gives a closed emitter. -/
theorem Emitter.isClosed_ofDisc {g : Disc Λ} (hg : g.source = []) (B : List ι)
    (hB : B.map lab = g.target)
    (hd : ∀ α, Φ.toIntervalFunctor.discBoundary Φ.act g α = 0) :
    (Emitter.ofDisc (Φ := Φ) g hg B hB).IsClosed := fun S x => by
  show Φ.d _ (Φ.slotAct lab g (I := []) hg.symm hB S (Φ.relabel lab S (S ++ []) x)) =
    (g.deg dim).negOnePow • Φ.slotAct lab g (I := []) hg.symm hB S
      (Φ.relabel lab S (S ++ []) (Φ.d _ x))
  rw [Φ.d_slotAct, hd, LinearMap.zero_apply, map_zero, add_zero, Φ.d_relabel]

/-- Closed emitters pass the differential with the sign of their degree. -/
theorem Emitter.d_emit : ∀ {cs : List (Emitter Φ lab)}, (∀ c ∈ cs, c.IsClosed) →
    ∀ (S : List ι) (x : Φ.obj (S.map lab)),
      Φ.d _ (emit cs S x) = (Emitter.totalDeg cs).negOnePow • emit cs S (Φ.d _ x)
  | [], _, S, x => by
    rw [show Emitter.totalDeg ([] : List (Emitter Φ lab)) = 0 from rfl, Int.negOnePow_zero,
      one_smul]
    exact Φ.d_relabel x
  | c :: cs, h, S, x => by
    rw [emit_cons_apply, emit_cons_apply, Φ.d_relabel, h c List.mem_cons_self,
      d_emit (fun c hc => h c (List.mem_cons_of_mem _ hc)), LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_smul, ← Int.negOnePow_add]
    simp [Emitter.totalDeg]

end ChainFactorization.UnitalExtendedCalabiYau
