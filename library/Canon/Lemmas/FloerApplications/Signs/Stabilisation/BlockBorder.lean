/-
Framings of a map that has another as a summand with an invertible complement.
-/
import Canon.Lemmas.InstantonFloer.RelSignCocycle
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Framings carried to a stabilised map

Let a map `D'` have a map `D` as a summand and be bijective on a complement.  A framing of `D`,
its vectors included and its functions read through the projection, frames `D'`; the carried
framings compare by the same matrix, so relative signs are kept, and along a path whose part on
the complement is constant so are transported signs.  This is the linear algebra behind the
invariance of coherent orientations under stabilisation (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, §10).

## Main definitions

* `FarFloer.Signs.carryBorder`: a border carried to other spaces.
* `FarFloer.Signs.IsStabilisedMap`: the map `D'` is `D` stabilised.

## Main results

* `FarFloer.Signs.IsStabilisedMap.isFraming_transport`: carried framings are framings.
* `FarFloer.Signs.IsStabilisedMap.relSign_transport`: they keep the relative sign.
* `FarFloer.Signs.transportSign_transport`: they keep the transported sign.
-/

open Set SingularInstanton

noncomputable section

namespace FarFloer.Signs

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']

/-- A border carried along a map `j` of the right-hand sides and a map `r` of the unknowns to
other spaces: its vectors are the images under `j`, its functions are read through `r`. -/
def carryBorder (j : T → T') (r : U' → U) (b : Border U T) : Border U' T' :=
  ⟨b.m, b.n, fun k => j (b.ψ k), fun u => b.Q (r u), b.M⟩

/-- The map `D'` is `D` stabilised: `i`, `j` include and `r`, `q` project the unknowns and the
right-hand sides, compatibly with the maps, and `D'` is bijective on the complement. -/
structure IsStabilisedMap (D : U → T) (D' : U' → T') (U0 : Submodule ℝ U) (T0 : Submodule ℝ T)
    (U0' : Submodule ℝ U') (T0' : Submodule ℝ T') (i : U →ₗ[ℝ] U') (r : U' →ₗ[ℝ] U)
    (j : T →ₗ[ℝ] T') (q : T' →ₗ[ℝ] T) : Prop where
  isLinearMap : IsLinearMap ℝ fun u : U0' => D' u
  incl_mem : ∀ u ∈ U0, i u ∈ U0'
  proj_mem : ∀ u ∈ U0', r u ∈ U0
  inclTarget_mem : ∀ f ∈ T0, j f ∈ T0'
  projTarget_mem : ∀ f ∈ T0', q f ∈ T0
  proj_incl : ∀ u ∈ U0, r (i u) = u
  projTarget_incl : ∀ f ∈ T0, q (j f) = f
  map_incl : ∀ u ∈ U0, D' (i u) = j (D u)
  projTarget_map : ∀ u ∈ U0', q (D' u) = D (r u)
  complement : ∀ f ∈ T0', q f = 0 → ∃! w, w ∈ U0' ∧ r w = 0 ∧ D' w = f

variable {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'}
  {i : U →ₗ[ℝ] U'} {r : U' →ₗ[ℝ] U} {j : T →ₗ[ℝ] T'} {q : T' →ₗ[ℝ] T}

namespace IsStabilisedMap

variable {D : U → T} {D' : U' → T'} (h : IsStabilisedMap D D' U0 T0 U0' T0' i r j q)
  {m n : ℕ} {ψ : Fin m → T} {Q : U → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
  {f : T'} {y : Fin n → ℝ}
include h

/-- The equations of the carried border have one solution: that of the border for the projected
right-hand side, included, with the solution on the complement. -/
theorem solution_spec (hψ : ∀ k, ψ k ∈ T0) (hf : f ∈ T0')
    (hsol : ∃! x : U × (Fin m → ℝ), x.1 ∈ U0 ∧ Border.extend D ψ Q M x = (q f, y)) :
    (∃! x : U' × (Fin m → ℝ), x.1 ∈ U0' ∧
      Border.extend D' (fun k => j (ψ k)) (fun u => Q (r u)) M x = (f, y)) ∧
    ∀ w ∈ U0', r w = 0 → D' w = f - j (q f) →
      Border.solve D' (U0' : Set U') (fun k => j (ψ k)) (fun u => Q (r u)) M (f, y) =
        (i (Border.solve D (U0 : Set U) ψ Q M (q f, y)).1 + w,
          (Border.solve D (U0 : Set U) ψ Q M (q f, y)).2) := by
  obtain ⟨⟨u, p⟩, ⟨hu, hup⟩, huniq⟩ := hsol
  have h1 : D u + ∑ k, p k • ψ k = q f := congrArg Prod.fst hup
  have h2 : Q u + M.mulVec p = y := congrArg Prod.snd hup
  have hsum : ∀ c : Fin m → ℝ, j (∑ k, c k • ψ k) = ∑ k, c k • j (ψ k) := fun c => by
    simp only [map_sum, map_smul]
  have hadd : ∀ a ∈ U0', ∀ b ∈ U0', D' (a + b) = D' a + D' b := fun a ha b hb =>
    h.isLinearMap.map_add ⟨a, ha⟩ ⟨b, hb⟩
  have hmem : f - j (q f) ∈ T0' := T0'.sub_mem hf (h.inclTarget_mem _ (h.projTarget_mem _ hf))
  have hzero : q (f - j (q f)) = 0 := by
    rw [map_sub, h.projTarget_incl _ (h.projTarget_mem _ hf), sub_self]
  obtain ⟨w, ⟨hw, hrw, hDw⟩, hwu⟩ := h.complement _ hmem hzero
  have hcand : ∀ w' ∈ U0', r w' = 0 → D' w' = f - j (q f) → i u + w' ∈ U0' ∧
      Border.extend D' (fun k => j (ψ k)) (fun u => Q (r u)) M (i u + w', p) = (f, y) := by
    intro w' hw' hr' hd'
    refine ⟨U0'.add_mem (h.incl_mem u hu) hw', Prod.ext ?_ ?_⟩
    · show D' (i u + w') + ∑ k, p k • j (ψ k) = f
      rw [hadd _ (h.incl_mem u hu) _ hw', h.map_incl u hu, hd', ← hsum, ← h1, map_add]
      abel
    · show Q (r (i u + w')) + M.mulVec p = y
      rw [map_add, h.proj_incl u hu, hr', add_zero, h2]
  have hex : ∃! x : U' × (Fin m → ℝ), x.1 ∈ U0' ∧
      Border.extend D' (fun k => j (ψ k)) (fun u => Q (r u)) M x = (f, y) := by
    refine ⟨(i u + w, p), hcand w hw hrw hDw, ?_⟩
    rintro ⟨u', p'⟩ ⟨hu', he⟩
    have e1 : D' u' + ∑ k, p' k • j (ψ k) = f := congrArg Prod.fst he
    have e2 : Q (r u') + M.mulVec p' = y := congrArg Prod.snd he
    have hx : (r u', p') = (u, p) := huniq _ ⟨h.proj_mem u' hu', Prod.ext (by
      show D (r u') + ∑ k, p' k • ψ k = q f
      conv_rhs => rw [← e1, map_add, h.projTarget_map u' hu', map_sum]
      simp only [map_smul, h.projTarget_incl _ (hψ _)]) e2⟩
    obtain ⟨hru, rfl⟩ := Prod.ext_iff.1 hx
    refine Prod.ext ?_ rfl
    have hd : u' - i u ∈ U0' := U0'.sub_mem hu' (h.incl_mem u hu)
    have hDd : D' (u' - i u) = f - j (q f) := by
      have e := hadd _ hd _ (h.incl_mem u hu)
      rw [sub_add_cancel, h.map_incl u hu] at e
      rw [← h1, map_add, hsum, ← e1, e]
      abel
    have := hwu (u' - i u) ⟨hd, by
      rw [map_sub, h.proj_incl u hu, show r u' = u from hru, sub_self], hDd⟩
    show u' = i u + w
    rw [← this]
    abel
  refine ⟨hex, fun w' hw' hr' hd' => ?_⟩
  rw [show Border.solve D (U0 : Set U) ψ Q M (q f, y) = (u, p) from
    Border.solve_eq ⟨(u, p), ⟨hu, hup⟩, huniq⟩ ⟨hu, hup⟩]
  exact Border.solve_eq hex (hcand w' hw' hr' hd')

variable {Q0 : Set (U → ℝ)} {Q0' : Set (U' → ℝ)} (hQ : ∀ l ∈ Q0, (fun u => l (r u)) ∈ Q0')
include hQ

/-- **A carried framing is a framing.** -/
theorem isFraming_transport {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) :
    (carryBorder j r b).IsFraming D' U0' T0' Q0' := by
  obtain ⟨hψ, hQ0, hadd, hsmul, hsol⟩ := hb
  refine ⟨fun k => h.inclTarget_mem _ (hψ k), fun k => hQ _ (hQ0 k), fun u hu v hv => ?_,
    fun c u hu => ?_, fun f hf y => (h.solution_spec hψ hf (hsol _ (h.projTarget_mem f hf) y)).1⟩
  · show b.Q (r (u + v)) = b.Q (r u) + b.Q (r v)
    rw [map_add]
    exact hadd _ (h.proj_mem u hu) _ (h.proj_mem v hv)
  · show b.Q (r (c • u)) = c • b.Q (r u)
    rw [map_smul]
    exact hsmul c _ (h.proj_mem u hu)

/-- **Carried framings have the same relative sign.** -/
theorem relSign_transport (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) :
    relSign D' U0' T0' Q0' (carryBorder j r f) (carryBorder j r g) = relSign D U0 T0 Q0 f g := by
  have hidx := hf.index_eq hD hg
  rw [relSign, relSign, if_pos ⟨h.isFraming_transport hQ hf, h.isFraming_transport hQ hg, hidx⟩,
    if_pos ⟨hf, hg, hidx⟩]
  suffices Border.compMatrix D' (U0' : Set U') ((carryBorder j r f).padψ (f.m + g.m))
      ((carryBorder j r g).padψ (f.m + g.m)) ((carryBorder j r f).padQ (f.n + g.m))
      ((carryBorder j r g).padQ (f.n + g.m)) ((carryBorder j r f).padM (f.m + g.m) (f.n + g.m))
      ((carryBorder j r g).padM (f.m + g.m) (f.n + g.m)) =
    Border.compMatrix D (U0 : Set U) (f.padψ (f.m + g.m)) (g.padψ (f.m + g.m))
      (f.padQ (f.n + g.m)) (g.padQ (f.n + g.m)) (f.padM (f.m + g.m) (f.n + g.m))
      (g.padM (f.m + g.m) (f.n + g.m)) from congrArg (fun A => (SignType.sign A.det : ℤ)) this
  have hψ : ∀ b : Border U T, (carryBorder j r b).padψ (f.m + g.m) =
      fun k => j (b.padψ (f.m + g.m) k) := fun b => funext fun k => by
    simp only [Border.padψ]
    by_cases hk : (k : ℕ) < b.m
    · rw [dif_pos hk, dif_pos (show (k : ℕ) < (carryBorder j r b).m from hk)]
      rfl
    · rw [dif_neg hk, dif_neg (show ¬(k : ℕ) < (carryBorder j r b).m from hk), map_zero]
  have hQp : ∀ b : Border U T, (carryBorder j r b).padQ (f.n + g.m) =
      fun u => b.padQ (f.n + g.m) (r u) := fun b => rfl
  have hMp : ∀ b : Border U T, (carryBorder j r b).padM (f.m + g.m) (f.n + g.m) =
      b.padM (f.m + g.m) (f.n + g.m) := fun b => rfl
  have hs := hg.isUniquelySolvable_pad (μ := f.m + g.m) (ν := f.n + g.m) f.m (by omega) hidx
  have hmem : ∀ k, f.padψ (f.m + g.m) k - g.padψ (f.m + g.m) k ∈ T0 := fun k =>
    T0.sub_mem ((hf.isUniquelySolvable_pad g.m rfl rfl).mem k) (hs.mem k)
  ext l k
  simp only [Border.compMatrix, hψ, hQp, hMp, Matrix.of_apply]
  set w : T × (Fin (f.n + g.m) → ℝ) := Sum.elim
    (fun k => (f.padψ (f.m + g.m) k - g.padψ (f.m + g.m) k, (0 : Fin (f.n + g.m) → ℝ)))
    (fun k => ((0 : T), Pi.single k (1 : ℝ))) k with hw
  have hw1 : w.1 ∈ T0 := by
    rw [hw]
    cases k <;> simp [hmem]
  have hwe : (Sum.elim (fun k => (j (f.padψ (f.m + g.m) k) - j (g.padψ (f.m + g.m) k),
      (0 : Fin (f.n + g.m) → ℝ))) (fun k => ((0 : T'), Pi.single k (1 : ℝ))) k) =
      (j w.1, w.2) := by
    rw [hw]
    cases k <;> simp
  rw [hwe, (h.solution_spec hs.mem (h.inclTarget_mem _ hw1)
    (hs.existsUnique _ (h.projTarget_mem _ (h.inclTarget_mem _ hw1)) w.2)).2 0 U0'.zero_mem
      (map_zero r) (by rw [h.projTarget_incl _ hw1, sub_self]; exact h.isLinearMap.map_zero),
    h.projTarget_incl _ hw1]
  have hu : (Border.solve D (U0 : Set U) (g.padψ (f.m + g.m)) (g.padQ (f.n + g.m))
      (g.padM (f.m + g.m) (f.n + g.m)) w).1 ∈ U0 :=
    (Border.solve_spec (hs.existsUnique _ hw1 w.2).exists).1
  simp only [add_zero, Prod.mk.eta, h.proj_incl _ hu]

end IsStabilisedMap

variable {Q0 : Set (U → ℝ)} {Q0' : Set (U' → ℝ)}

/-- **Carried framings have the same transported sign**, when the part of the maps on the
complement is constant and the forms on the stabilised unknowns restrict to forms. -/
theorem transportSign_transport {D : ℝ → U → T} {D' : ℝ → U' → T'}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsStabilisedMap (D t) (D' t) U0 T0 U0' T0' i r j q)
    (hconst : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ U0', r w = 0 → D' t w = D' 0 w)
    (hQ : ∀ l ∈ Q0, (fun u => l (r u)) ∈ Q0') (hQi : ∀ l ∈ Q0', (fun u => l (i u)) ∈ Q0)
    (hQadd : ∀ l ∈ Q0', ∀ u v : U', l (u + v) = l u + l v) {f0 f1 : Border U T} {s : ℤ}
    (h0 : f0.IsFraming (D 0) U0 T0 Q0) (h1 : f1.IsFraming (D 1) U0 T0 Q0)
    (hs : TransportSign D U0 T0 Q0 f0 f1 s) :
    TransportSign D' U0' T0' Q0' (carryBorder j r f0) (carryBorder j r f1) s := by
  obtain ⟨hl, N, c, g, hc0, hc1, hmono, hfr, hcont, rfl⟩ := hs
  have hI : ∀ k, c k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨hc0 ▸ hmono.monotone (Fin.zero_le k), hc1 ▸ hmono.monotone (Fin.le_last k)⟩
  have hsub : ∀ k : Fin (N + 1), Icc (c k.castSucc) (c k.succ) ⊆ Icc 0 1 := fun k =>
    Icc_subset_Icc (hI _).1 (hI _).2
  have hlin : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u := fun t ht => by
    obtain ⟨⟨E, hE, hl'⟩, -⟩ := hl t ht
    obtain rfl : E = U0 := SetLike.coe_injective hE
    exact hl'
  refine ⟨fun t ht => ⟨⟨U0', rfl, (h t ht).isLinearMap⟩, T0', rfl⟩, N, c,
    fun k => carryBorder j r (g k), hc0, hc1, hmono,
    fun k t ht => (h t (hsub k ht)).isFraming_transport hQ (hfr k t ht), ?_, ?_⟩
  · intro k f hf y
    obtain ⟨w, ⟨hw, hrw, hDw⟩, -⟩ := (h 0 (left_mem_Icc.2 zero_le_one)).complement (f - j (q f))
      (T0'.sub_mem hf ((h 0 (left_mem_Icc.2 zero_le_one)).inclTarget_mem _
        ((h 0 (left_mem_Icc.2 zero_le_one)).projTarget_mem _ hf)))
      (by rw [map_sub, (h 0 (left_mem_Icc.2 zero_le_one)).projTarget_incl _
        ((h 0 (left_mem_Icc.2 zero_le_one)).projTarget_mem _ hf), sub_self])
    have key : ∀ t ∈ Icc (c k.castSucc) (c k.succ),
        Border.solve (D' t) (U0' : Set U') (carryBorder j r (g k)).ψ (carryBorder j r (g k)).Q
          (carryBorder j r (g k)).M (f, y) =
        (i (Border.solve (D t) (U0 : Set U) (g k).ψ (g k).Q (g k).M (q f, y)).1 + w,
          (Border.solve (D t) (U0 : Set U) (g k).ψ (g k).Q (g k).M (q f, y)).2) := fun t ht => by
      have ht' := hsub k ht
      obtain ⟨hψ, -, -, -, hsol⟩ := hfr k t ht
      exact ((h t ht').solution_spec hψ hf (hsol _ ((h t ht').projTarget_mem f hf) y)).2 w hw hrw
        ((hconst t ht' w hw hrw).trans hDw)
    have hqf : q f ∈ T0 := (h 0 (left_mem_Icc.2 zero_le_one)).projTarget_mem f hf
    obtain ⟨hp, hu⟩ := hcont k _ hqf y
    refine ⟨hp.congr fun t ht => congrArg Prod.snd (key t ht), fun l hl' => ?_⟩
    refine ((hu _ (hQi l hl')).add (continuousOn_const (c := l w))).congr fun t ht => ?_
    exact (congrArg (fun x => l x.1) (key t ht)).trans (hQadd l hl' _ w)
  · congr 1
    · congr 1
      · exact (h 0 (left_mem_Icc.2 zero_le_one)).relSign_transport hQ
          (hlin 0 (left_mem_Icc.2 zero_le_one)) h0
          (hfr 0 0 ⟨le_of_eq (by simp [hc0]), hc0 ▸ hmono.monotone (Fin.zero_le _)⟩)
      · refine Finset.prod_congr rfl fun k _ => ?_
        refine (h _ (hI _)).relSign_transport hQ (hlin _ (hI _)) (hfr k.castSucc _ ⟨?_, ?_⟩)
          (hfr k.succ _ ⟨le_rfl, hmono.monotone (Fin.castSucc_le_succ _)⟩)
        · exact hmono.monotone (by simp [Fin.le_def])
        · exact le_of_eq (congrArg c (Fin.succ_castSucc k).symm)
    · exact (h 1 (right_mem_Icc.2 zero_le_one)).relSign_transport hQ
        (hlin 1 (right_mem_Icc.2 zero_le_one))
        (hfr (Fin.last N) 1 ⟨hc1 ▸ hmono.monotone (Fin.le_last _),
          le_of_eq (by rw [Fin.succ_last, hc1])⟩) h1

end FarFloer.Signs

end
