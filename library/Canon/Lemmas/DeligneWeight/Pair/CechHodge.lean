/-
Decreasing filtrations of complexes with local conditions, and of their Čech complexes.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Fine
import Canon.Lemmas.DeligneWeight.Pair.HodgeAt

/-!
# Hodge filtrations given by local conditions

Besides its increasing filtration, a complex with local conditions may have a decreasing one that is
given by local conditions as well, like the forms of the types `(p, q)` with `p ≥ a`.  It gives a
decreasing filtration of the Čech complex.

If a map is a local quasi-isomorphism also between the steps of such filtrations, it is bijective on
the cohomology of the steps of the filtrations of the Čech complexes.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.LocalFiltration F`: the decreasing filtrations.
* `FurtherNotions.DeligneWeight.LocalComplex.LocalFiltration.step Q a`: the complex of the elements in
  the step `a`.
* `FurtherNotions.DeligneWeight.LocalComplex.LocalFiltration.cech Q`: the filtration of the Čech
  complex.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.LocalFiltration.filteredBijective_cechHom`
* `FurtherNotions.DeligneWeight.LocalComplex.LocalFiltration.filteredBijective_constHom`
-/

open Topology Set

noncomputable section

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v v'

/-- A **decreasing filtration by local conditions** of a complex with local conditions. -/
structure LocalFiltration {X : Type u} (F : LocalComplex.{u, v} X) where
  /-- The elements that belong to the step `a` over the subset `V`. -/
  Q : ℤ → Set X → AddSubgroup F.A
  antitone_Q : ∀ V, Antitone fun a => Q a V
  Q_zero : ∀ V, Q 0 V = ⊤
  anti : ∀ {a V V'}, V ⊆ V' → Q a V' ≤ Q a V
  d_mem : ∀ {a V x}, x ∈ Q a V → F.d x ∈ Q a V

namespace LocalFiltration

section

variable {X : Type u} {F : LocalComplex.{u, v} X} (Q : F.LocalFiltration) {n m a : ℤ} {w : F.Cech}

/-- The complex of the elements that belong to the step `a`. -/
def step (a : ℤ) : LocalComplex X where
  A := F.A
  d := F.d
  P V n m := Q.Q a V ⊓ F.P V n m
  d_d := F.d_d
  anti h _ _ _ hx := ⟨Q.anti h hx.1, F.anti h hx.2⟩
  mono h _ hx := ⟨hx.1, F.mono h hx.2⟩
  d_mem hx := ⟨Q.d_mem hx.1, F.d_mem hx.2⟩
  mem_empty hx m' := ⟨hx.1, F.mem_empty hx.2 m'⟩

/-- The complex `F` with the condition of the step `a` only. -/
def conditions (a : ℤ) : LocalComplex X where
  A := F.A
  d := F.d
  P V _ _ := Q.Q a V
  d_d := F.d_d
  anti h _ _ _ hx := Q.anti h hx
  mono _ _ hx := hx
  d_mem := Q.d_mem
  mem_empty hx _ := hx

variable [TopologicalSpace X]

/-- The **filtration of the Čech complex**: the cochains whose value at the points `x` belongs to
the step `a` over the intersection of neighbourhoods of these points. -/
def cech (a : ℤ) : AddSubgroup F.Cech := (Q.conditions a).cechStep 0 0

theorem antitone_cech : Antitone Q.cech :=
  fun _ _ h _ ⟨N, hN, hw⟩ => ⟨N, hN, fun b x => Q.antitone_Q _ h (hw b x)⟩

theorem cech_zero : Q.cech 0 = ⊤ :=
  top_unique fun _ _ => ⟨fun _ => univ, fun _ => Filter.univ_mem, fun _ _ =>
    (Q.Q_zero _).ge (AddSubgroup.mem_top _)⟩

variable {Q}

theorem cechD_mem_cech (hw : w ∈ Q.cech a) : F.cechD w ∈ Q.cech a :=
  cechD_mem (F := Q.conditions a) hw

/-- The steps of the Čech complex of the elements in the step `a`. -/
theorem mem_cechStep_step : w ∈ (Q.step a).cechStep n m ↔ w ∈ Q.cech a ∧ w ∈ F.cechStep n m :=
  ⟨fun ⟨N, hN, h⟩ => ⟨⟨N, hN, fun b x => (h b x).1⟩, N, hN, fun b x => (h b x).2⟩,
    fun ⟨⟨N, hN, h⟩, N', hN', h'⟩ => ⟨fun x => N x ∩ N' x,
      fun x => Filter.inter_mem (hN x) (hN' x), fun b x =>
        ⟨Q.anti (iInter_mono fun _ => inter_subset_left) (h b x),
          F.anti (iInter_mono fun _ => inter_subset_right) (h' b x)⟩⟩⟩

end

variable {X : Type u} {F : LocalComplex.{u, v} X} {G : LocalComplex.{u, v'} X}
  {Q : F.LocalFiltration} {R : G.LocalFiltration} {φ : F.Hom G} {m : ℤ}

/-- A map that respects the filtrations, on the elements in the step `a`. -/
def mapStep (hφ : ∀ {a V x}, x ∈ Q.Q a V → φ.f x ∈ R.Q a V) (a : ℤ) :
    (Q.step a).Hom (R.step a) where
  f := φ.f
  f_d := φ.f_d
  f_mem hx := ⟨hφ hx.1, φ.f_mem hx.2⟩

/-- If a map is a local quasi-isomorphism between the steps of two filtrations, it is bijective on
the cohomology of the steps of the filtrations of the Čech complexes. -/
theorem filteredBijective_cechHom [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {hφ : ∀ {a V x}, x ∈ Q.Q a V → φ.f x ∈ R.Q a V} (h : ∀ a, (mapStep hφ a).IsLocalQuasiIso m)
    (hF : F.IsBoundedBelow) (hG : G.IsBoundedBelow) :
    φ.cechHom.FilteredBijective Q.cech R.cech m := by
  obtain ⟨k, hk⟩ := hF m
  obtain ⟨k', hk'⟩ := hG m
  have key a := (h a).bijectiveBetween (k := min k k')
    (fun V n hn x hx => ⟨hx.1, hk V n (by omega) x hx.2⟩)
    fun V n hn x hx => ⟨hx.1, hk' V n (by omega) x hx.2⟩
  have map_mem {a x} (hx : x ∈ Q.cech a) : φ.cechHom x ∈ R.cech a :=
    let ⟨N, hN, hx⟩ := hx
    ⟨N, hN, fun b y => hφ (hx b y)⟩
  refine ⟨map_mem, fun {a n x} hx hx' ⟨y, hy, hxy⟩ => ?_, fun {a n y} hy hy' => ?_⟩
  · obtain ⟨z, hz, hxz⟩ := FilteredComplex.mem_coboundaries.1 <| (key a).mem_coboundaries n x
      ⟨mem_cechStep_step.2 ⟨hx, hx'.1⟩, mem_cechStep_step.2 ⟨cechD_mem_cech hx, hx'.2⟩⟩ <|
      FilteredComplex.mem_coboundaries.2 ⟨y, mem_cechStep_step.2 hy, mem_cechStep_step.2
        ⟨sub_mem (map_mem hx) (cechD_mem_cech hy.1), hxy⟩⟩
    exact ⟨z, mem_cechStep_step.1 hz, (mem_cechStep_step.1 hxz).2⟩
  · obtain ⟨x, hx, hxy⟩ := (key a).exists_lift n y
      ⟨mem_cechStep_step.2 ⟨hy, hy'.1⟩, mem_cechStep_step.2 ⟨cechD_mem_cech hy, hy'.2⟩⟩
    obtain ⟨z, hz, h⟩ := FilteredComplex.mem_coboundaries.1 hxy
    exact ⟨x, ⟨(mem_cechStep_step.1 hx.1).1, (mem_cechStep_step.1 hx.1).2,
      (mem_cechStep_step.1 hx.2).2⟩, z, mem_cechStep_step.1 hz, (mem_cechStep_step.1 h).2⟩

/-- If the complexes of the elements in the steps of a filtration are fine, their cohomology is that
of the steps of the filtration of the Čech complex. -/
theorem filteredBijective_constHom [TopologicalSpace X] (h : ∀ a, (Q.step a).IsFine)
    (hF : F.IsBoundedBelow) : F.constHom.FilteredBijective (fun a => Q.Q a univ) Q.cech m := by
  obtain ⟨k, hk⟩ := hF m
  have key a := (h a).bijectiveBetween_constHom fun V n hn x hx => ⟨hx.1, hk V n hn x hx.2⟩
  have map_mem {a x} (hx : x ∈ Q.Q a univ) : F.constHom x ∈ Q.cech a :=
    (Q.conditions a).constHom.map_mem (n := 0) (m := 0) hx
  refine ⟨map_mem, fun {a n x} hx hx' ⟨y, hy, hxy⟩ => ?_, fun {a n y} hy hy' => ?_⟩
  · obtain ⟨z, hz, hxz⟩ := FilteredComplex.mem_coboundaries.1 <| (key a).mem_coboundaries n x
      ⟨⟨hx, hx'.1⟩, Q.d_mem hx, hx'.2⟩ <| FilteredComplex.mem_coboundaries.2
        ⟨y, mem_cechStep_step.2 hy, mem_cechStep_step.2
          ⟨sub_mem (map_mem hx) (cechD_mem_cech hy.1), hxy⟩⟩
    exact ⟨z, hz, hxz.2⟩
  · obtain ⟨x, hx, hxy⟩ := (key a).exists_lift n y
      ⟨mem_cechStep_step.2 ⟨hy, hy'.1⟩, mem_cechStep_step.2 ⟨cechD_mem_cech hy, hy'.2⟩⟩
    obtain ⟨z, hz, h⟩ := FilteredComplex.mem_coboundaries.1 hxy
    exact ⟨x, ⟨hx.1.1, hx.1.2, hx.2.2⟩, z, mem_cechStep_step.1 hz, (mem_cechStep_step.1 h).2⟩

end LocalFiltration

end FurtherNotions.DeligneWeight.LocalComplex

end
