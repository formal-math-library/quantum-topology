/-
The complex of the truncated smooth forms off a divisor together with their residues.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Truncation

/-!
# Residues of closed smooth forms

Let some closed forms of degree `m` off a normal crossings divisor, the logarithmic ones, have
residues.  If each closed form is near each point cohomologous to such a form, it has a residue as
well.  The truncated smooth forms with their residues are again a complex with local conditions.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.ResidueRelation F S m`: closed elements of degree `m` of
  `F` with residues in `S`.
* `FurtherNotions.DeligneWeight.LocalComplex.ResidueRelation.near R x`: the closed elements with
  residues near `x`.
* `FurtherNotions.DeligneWeight.LocalComplex.ResidueRelation.complex R`: the truncated elements with
  their residues.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.ResidueRelation.isLocalQuasiIso_fstHom`: the residues do
  not change the cohomology of the graded piece.
-/

open Topology Set

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v v'

/-- A **residue relation**: over each set some closed elements of degree `m` of the complex `F`,
with elements of degree `m` of the complex `S`, their residues, which are closed too. -/
structure ResidueRelation {X : Type u} (F : LocalComplex.{u, v} X) (S : LocalComplex.{u, v'} X)
    (m : ℤ) where
  /-- The elements with their residues. -/
  rel : Set X → AddSubgroup (F.A × S.A)
  anti : Antitone rel
  fst_mem : ∀ {V p}, p ∈ rel V → p.1 ∈ F.P V m 0
  d_fst_mem : ∀ {V p}, p ∈ rel V → F.d p.1 ∈ F.P V (m + 1) (-1)
  snd_mem : ∀ {V p}, p ∈ rel V → p.2 ∈ S.P V m m
  d_snd_mem : ∀ {V p}, p ∈ rel V → S.d p.2 ∈ S.P V (m + 1) (m - 1)

namespace ResidueRelation

variable {X : Type u} [TopologicalSpace X] {F : LocalComplex.{u, v} X} {S : LocalComplex.{u, v'} X}
  {m : ℤ} (R : ResidueRelation F S m)

/-- The closed elements with their **residues near `x`**: they are cohomologous there to elements of
the relation. -/
def near (x : X) : AddSubgroup (F.A × S.A) where
  carrier := {p | ∃ N ∈ 𝓝 x, ∃ q ∈ R.rel N, ∃ u ∈ F.P N (m - 1) 0,
    p.1 - q.1 - F.d u ∈ F.P N m (-1) ∧ p.2 - q.2 ∈ S.P N m (m - 1)}
  zero_mem' := ⟨univ, Filter.univ_mem, 0, zero_mem _, 0, zero_mem _, by simp [zero_mem]⟩
  add_mem' := by
    rintro p p' ⟨N, hN, q, hq, u, hu, h₁, h₂⟩ ⟨N', hN', q', hq', u', hu', h₁', h₂'⟩
    refine ⟨N ∩ N', Filter.inter_mem hN hN', q + q', add_mem (R.anti inter_subset_left hq)
      (R.anti inter_subset_right hq'), u + u', add_mem (F.anti inter_subset_left hu)
        (F.anti inter_subset_right hu'), ?_, ?_⟩
    · convert add_mem (F.anti inter_subset_left h₁) (F.anti inter_subset_right h₁') using 1
      simp only [Prod.fst_add, map_add]
      abel
    · convert add_mem (S.anti inter_subset_left h₂) (S.anti inter_subset_right h₂') using 1
      simp only [Prod.snd_add]
      abel
  neg_mem' := by
    rintro p ⟨N, hN, q, hq, u, hu, h₁, h₂⟩
    refine ⟨N, hN, -q, neg_mem hq, -u, neg_mem hu, ?_, ?_⟩
    · convert neg_mem h₁ using 1
      simp only [Prod.fst_neg, map_neg]
      abel
    · convert neg_mem h₂ using 1
      simp only [Prod.snd_neg]
      abel

variable {R} in
theorem mem_near {N : Set X} {x : X} (hN : N ∈ 𝓝 x) {p : F.A × S.A} (hp : p ∈ R.rel N) :
    p ∈ R.near x :=
  ⟨N, hN, p, hp, 0, zero_mem _, by simp [zero_mem]⟩

/-- The pairs that satisfy the condition on **residues near `x`** in degree `n`: the residue is zero
if `n ≠ m`.  The degree of the elements themselves is asked for in `complex`. -/
def nearDegree (n : ℤ) (x : X) : AddSubgroup (F.A × S.A) where
  carrier := {p | (n = m → p ∈ R.near x) ∧ (n ≠ m → ∃ N ∈ 𝓝 x, p.2 ∈ S.P N n (m - 1))}
  zero_mem' := ⟨fun _ => zero_mem _, fun _ => ⟨univ, Filter.univ_mem, zero_mem _⟩⟩
  add_mem' := fun hp hq => ⟨fun h => add_mem (hp.1 h) (hq.1 h), fun h =>
    let ⟨N, hN, h₁⟩ := hp.2 h
    let ⟨N', hN', h₂⟩ := hq.2 h
    ⟨N ∩ N', Filter.inter_mem hN hN', add_mem (S.anti inter_subset_left h₁)
      (S.anti inter_subset_right h₂)⟩⟩
  neg_mem' := fun hp => ⟨fun h => neg_mem (hp.1 h), fun h =>
    let ⟨N, hN, h₁⟩ := hp.2 h
    ⟨N, hN, neg_mem h₁⟩⟩

variable {R} {n : ℤ} {x : X} {V : Set X} {p : F.A × S.A}

theorem d_mem_nearDegree (hV : V ∈ 𝓝 x) (h : p.1 ∈ F.P V n 0) (hp : p ∈ R.nearDegree n x) :
    (F.d p.1, S.d p.2) ∈ R.nearDegree (n + 1) x := by
  refine ⟨fun hn => ?_, fun _ => ?_⟩
  · obtain ⟨N, hN, hp⟩ := hp.2 (by omega)
    refine ⟨N ∩ V, Filter.inter_mem hN hV, 0, zero_mem _, p.1, ?_, by simp [zero_mem], ?_⟩
    · rw [← hn, add_sub_cancel_right]
      exact F.anti inter_subset_right h
    · rw [← hn]
      simpa [hn] using S.anti inter_subset_left (S.d_mem hp)
  · by_cases hn : n = m
    · obtain ⟨N, hN, q, hq, u, hu, -, h₂⟩ := hp.1 hn
      refine ⟨N, hN, ?_⟩
      have := add_mem (S.d_mem h₂) (R.d_snd_mem hq)
      rwa [map_sub, sub_add_cancel, show m + 1 = n + 1 by omega] at this
    · obtain ⟨N, hN, hp⟩ := hp.2 hn
      exact ⟨N, hN, S.d_mem hp⟩

variable (R) in
/-- The **truncated elements with their residues**, as a complex with local conditions.  Only the
steps `m` and `m - 1` of the filtration matter. -/
abbrev complex : LocalComplex X where
  A := F.A × S.A
  d := F.d.prodMap S.d
  P V n k := (F.truncate.P V n (min k m)).prod (S.P V n k) ⊓
    ⨅ x ∈ interior V, R.nearDegree n x
  d_d p := Prod.ext (F.d_d _) (S.d_d _)
  anti h n k p hp := by
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_iInf] at hp ⊢
    exact ⟨⟨F.truncate.anti h hp.1.1, S.anti h hp.1.2⟩, fun x hx => hp.2 x (interior_mono h hx)⟩
  mono h p hp := ⟨⟨F.truncate.mono (by omega) hp.1.1, S.mono h hp.1.2⟩, hp.2⟩
  d_mem {V n k p} hp := by
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_iInf] at hp ⊢
    exact ⟨⟨F.truncate.d_mem hp.1.1, S.d_mem hp.1.2⟩, fun x hx =>
      d_mem_nearDegree (mem_interior_iff_mem_nhds.1 hx) hp.1.1.1 (hp.2 x hx)⟩
  mem_empty hp k := by
    simp only [AddSubgroup.mem_inf] at hp ⊢
    exact ⟨⟨F.truncate.mem_empty hp.1.1 _, S.mem_empty hp.1.2 _⟩, hp.2⟩

/-- The elements without their residues. -/
def fstHom : R.complex.Hom F.truncate where
  f := AddMonoidHom.fst _ _
  f_d _ := rfl
  f_mem hp := F.truncate.mono (by omega) hp.1.1

/-- The residues. -/
def sndHom : R.complex.Hom S where
  f := AddMonoidHom.snd _ _
  f_d _ := rfl
  f_mem hp := hp.1.2

/-- An element with a residue near `x` has it on a neighbourhood. -/
theorem exists_nhds_of_mem_near (hp : p ∈ R.near x) :
    ∃ N ∈ 𝓝 x, p.2 ∈ S.P N m m ∧ ∀ y ∈ interior N, p ∈ R.near y := by
  obtain ⟨N, hN, q, hq, u, hu, h₁, h₂⟩ := hp
  refine ⟨N, hN, ?_, fun y hy => ⟨N, mem_interior_iff_mem_nhds.1 hy, q, hq, u, hu, h₁, h₂⟩⟩
  simpa using add_mem (S.mono (by omega) h₂) (R.snd_mem hq)

/-- **Truncated elements and their residues.**  If near each point the closed elements of degree `m`
have residues and only zero is a residue of zero, then the elements with their residues have the
same cohomology as the elements alone, on the graded piece `m`. -/
theorem isLocalQuasiIso_fstHom
    (hR : ∀ x, ∀ N ∈ 𝓝 x, ∀ w ∈ F.P N m 0, F.d w ∈ F.P N (m + 1) (-1) → ∃ c, (w, c) ∈ R.near x)
    (h0 : ∀ x c, (0, c) ∈ R.near x → ∃ N ∈ 𝓝 x, c ∈ S.P N m (m - 1)) :
    R.fstHom.IsLocalQuasiIso m := by
  rintro x N hN n ⟨p, v⟩ ⟨hp, hv⟩ ⟨-, hpv⟩
  have hp : p ∈ R.complex.P N (n + 1) m := hp
  have hv : v ∈ F.truncate.P N n m := hv
  have hpv : p.1 + F.d v ∈ F.truncate.P N (n + 1) (m - 1) := hpv
  have hx : x ∈ interior N := mem_interior_iff_mem_nhds.2 hN
  have hpx : p ∈ R.nearDegree (n + 1) x := by
    have := (AddSubgroup.mem_inf.1 hp).2
    simp only [AddSubgroup.mem_iInf] at this
    exact this x hx
  suffices ∃ c, (∃ N' ∈ 𝓝 x, c ∈ S.P N' n m ∧ ∀ y ∈ interior N', (v, c) ∈ R.nearDegree n y) ∧
      ∃ N' ∈ 𝓝 x, p.2 + S.d c ∈ S.P N' (n + 1) (m - 1) by
    obtain ⟨c, ⟨N₁, hN₁, hc, hvc⟩, N₂, hN₂, hpc⟩ := this
    have hle : N ∩ N₁ ∩ N₂ ⊆ N := inter_subset_left.trans inter_subset_left
    have hle₁ : N ∩ N₁ ∩ N₂ ⊆ N₁ := inter_subset_left.trans inter_subset_right
    have hvc' : (v, c) ∈ R.complex.P (N ∩ N₁ ∩ N₂) n m := by
      simp only [AddSubgroup.mem_inf, AddSubgroup.mem_iInf]
      exact ⟨⟨F.truncate.anti hle (by simpa using hv), S.anti hle₁ hc⟩,
        fun y hy => hvc y (interior_mono hle₁ hy)⟩
    refine ⟨N ∩ N₁ ∩ N₂, Filter.inter_mem (Filter.inter_mem hN hN₁) hN₂, ((v, c), 0),
      ⟨by simpa using hvc', zero_mem _⟩, ?_, ?_⟩
    · have h1 := add_mem (R.complex.anti hle hp) (R.complex.d_mem hvc')
      simp only [AddSubgroup.mem_inf, AddSubgroup.mem_iInf] at h1
      have h2 : p + (F.d v, S.d c) ∈ R.complex.P (N ∩ N₁ ∩ N₂) (n + 1) (m - 1) := by
        simp only [AddSubgroup.mem_inf, AddSubgroup.mem_iInf]
        exact ⟨⟨F.truncate.anti hle (by simpa using hpv), S.anti inter_subset_right hpc⟩, h1.2⟩
      have h3 : p - -(F.d v, S.d c) ∈ R.complex.P (N ∩ N₁ ∩ N₂) (n + 1) (m - 1) := by
        rwa [sub_neg_eq_add]
      exact h3
    · have h3 : v - (v + F.d 0) ∈ F.truncate.P (N ∩ N₁ ∩ N₂) n (m - 1) := by
        rw [map_zero, add_zero, sub_self]
        exact zero_mem _
      exact h3
  by_cases hn : n = m
  · obtain ⟨c, hc⟩ := hR x N hN v (hn ▸ hv.1) (hn ▸ hv.2.2 hn.ge)
    obtain ⟨N₁, hN₁, hc₁, hc₁'⟩ := exists_nhds_of_mem_near hc
    obtain ⟨N₂, hN₂, hp₂⟩ := hpx.2 (by omega)
    obtain ⟨N₃, hN₃, hc₃⟩ := (d_mem_nearDegree (R := R) (n := n) (p := (v, c)) hN hv.1
      ⟨fun _ => hc, fun h => absurd hn h⟩).2 (by omega)
    exact ⟨c, ⟨N₁, hN₁, hn ▸ hc₁, fun y hy => ⟨fun _ => hc₁' y hy, fun h => absurd hn h⟩⟩,
      N₂ ∩ N₃, Filter.inter_mem hN₂ hN₃, add_mem (S.anti inter_subset_left hp₂)
        (S.anti inter_subset_right hc₃)⟩
  · refine ⟨0, ⟨univ, Filter.univ_mem, zero_mem _, fun y _ => ⟨fun h => absurd h hn, fun _ =>
      ⟨univ, Filter.univ_mem, zero_mem _⟩⟩⟩, ?_⟩
    rw [map_zero, add_zero]
    by_cases hn' : n + 1 = m
    · rw [hn']
      obtain ⟨N₁, hN₁, q, hq, u, hu, h₁, h₂⟩ := hpx.1 hn'
      refine h0 x _ ⟨N₁ ∩ N, Filter.inter_mem hN₁ hN, q, R.anti inter_subset_left hq, u + v,
        add_mem (F.anti inter_subset_left hu) (F.anti inter_subset_right ?_), ?_,
        S.anti inter_subset_left h₂⟩
      · simpa [← hn'] using hv.1
      · have := sub_mem (F.anti inter_subset_left h₁)
          (F.anti (inter_subset_right (s := N₁)) (hn' ▸ hpv.2.1 (by omega)))
        convert this using 1
        simp only [map_add]
        abel
    · exact hpx.2 hn'

end ResidueRelation

end FurtherNotions.DeligneWeight.LocalComplex
