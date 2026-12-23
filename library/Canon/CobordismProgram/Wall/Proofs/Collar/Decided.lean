import Canon.CobordismLow.Structured.Proofs.Stage.LocalInParameter
import Canon.CobordismLow.DimensionTwo.Proofs.Small.PointConditions
import Canon.CobordismProgram.Wall.Proofs.Collar.Germ

/-!
# Where a collar is decided

A piece over an embedded part of the parameters knows the family there near each of its points.
So a family has a collar when near each parameter some shrunk pullback has one, a family cut into
slabs with collars has one, and a family over finitely many embedded parts of the parameters has
one when the pieces over these parts have.

## Main results

* `CobordismProgram.Collar.HasCollar.eventually_of_piece`: what a piece knows.
* `CobordismProgram.Collar.HasCollar.of_cover`: collars from pieces over covering parts.
* `CobordismProgram.Collar.isLocalInParameter_collarSub`, `stageTower_le_collarSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismGeneral (labelType)
open CobordismLow (Opens.fieldBord Opens.value)
open scoped Topology

noncomputable section

namespace CobordismProgram.Collar

open CobordismLow

variable {n : ℕ} {L : Type} [TopologicalSpace L] {i m m' : ℕ} {k k' : Fin (n + 1) → ℕ}
  {a b : SimplexCategory} {σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}
  {τ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m' k' b}
  {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}

/-- A piece with a collar over an embedded part of the parameters makes the family a product
there, near the images of its wall points. -/
theorem HasCollar.eventually_of_piece (h : HasCollar τ) (hτ : Stage.IsPiece i σ τ c)
    (hc : Function.Injective c) (q : τ.family.total) (hq : q.1.1.1 0 = 0) :
    ∀ᶠ z in 𝓝 ((q.1.1, c q.1.2) : Point (n + 1) a.len), z.2 ∈ range c →
      (z ∈ σ.family.total ↔ (collarShear n z.1, z.2) ∈ σ.family.total) := by
  have hF : Topology.IsEmbedding fun z : Point (n + 1) b.len ↦ ((z.1, c z.2) :
      Point (n + 1) a.len) :=
    Topology.IsEmbedding.id.prodMap (c.continuous.isClosedEmbedding hc).isEmbedding
  have hev : ∀ᶠ z in 𝓝 q.1, (z.1, c z.2) ∈ σ.family.total ↔
      (collarShear n z.1, c z.2) ∈ σ.family.total := by
    filter_upwards [h.product q hq, hτ.eventually q.1 q.2,
      (tendsto_collarShear n hq).eventually (hτ.eventually q.1 q.2)] with z hz h₁ h₂
    exact ⟨fun hm ↦ hτ.mem_total _ (hz.1 (h₁ hm)), fun hm ↦ hτ.mem_total _ (hz.2 (h₂ hm))⟩
  rw [hF.isInducing.nhds_eq_comap] at hev
  filter_upwards [Filter.eventually_comap.1 hev] with z hz ⟨t, ht⟩
  simpa [ht] using hz (z.1, t) (Prod.ext rfl ht)

/-- **Collars from pieces.** Let a family be a piece of another.  It has a collar when, over a
neighbourhood of the image of each parameter in the range of its parameter map, finitely many
pieces of the other with collars have this point among theirs. -/
theorem HasCollar.of_cover {ρ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m' k' b}
    (hρ : Stage.IsPiece i σ ρ c)
    (hcover : ∀ p : ρ.family.total, p.1.1.1 0 = 0 →
      ∃ (I : Finset (Set (Canon.TopologicalSimplex a.len))),
        (∀ᶠ s in 𝓝 (c p.1.2), s ∈ range c → ∃ R ∈ I, s ∈ R) ∧ ∀ R ∈ I, c p.1.2 ∈ closure R →
          ∃ (m₁ : ℕ) (k₁ : Fin (n + 1) → ℕ) (e : SimplexCategory)
            (π : StructuredFamily (fieldStructure (labelType (n + 1) L)) m₁ k₁ e)
            (v : C(Canon.TopologicalSimplex e.len, Canon.TopologicalSimplex a.len))
            (q : π.family.total),
            Stage.IsPiece 0 σ π v ∧ Function.Injective v ∧ R ⊆ range v ∧ HasCollar π ∧
              q.1.1 = p.1.1 ∧ v q.1.2 = c p.1.2) :
    HasCollar ρ := by
  have key : ∀ p : ρ.family.total, p.1.1.1 0 = 0 →
      ∃ (m₁ : ℕ) (k₁ : Fin (n + 1) → ℕ) (e : SimplexCategory)
        (π : StructuredFamily (fieldStructure (labelType (n + 1) L)) m₁ k₁ e) (q : π.family.total),
        HasCollar π ∧ q.1.1 = p.1.1 ∧ Opens.value π q = Opens.value ρ p := fun p hp ↦ by
    obtain ⟨I, hI, hpc⟩ := hcover p hp
    obtain ⟨R, hR, hs⟩ := hI.self_of_nhds ⟨_, rfl⟩
    obtain ⟨m₁, k₁, e, π, v, q, hπ, -, -, hcol, hq₁, hq₂⟩ := hpc R hR (subset_closure hs)
    refine ⟨m₁, k₁, e, π, q, hcol, hq₁, (hπ.value_eq q.1 q.2).trans
      ((congrArg (Opens.value σ) ?_).trans (hρ.value_eq p.1 p.2).symm)⟩
    exact Subtype.ext (Prod.ext hq₁ hq₂)
  refine ⟨fun p hp j ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨_, _, _, π, q, hπ, hq, hv⟩ := key p hp
    rw [← hv]
    exact hπ.frame_tangent q (by rwa [hq]) j
  · obtain ⟨_, _, _, π, q, hπ, hq, hv⟩ := key p hp
    rw [← hv]
    exact hπ.frame_normal q (by rwa [hq])
  · obtain ⟨I, hI, hpc⟩ := hcover p hp
    have hnear : ∀ R ∈ I, ∀ᶠ z in 𝓝 ((p.1.1, c p.1.2) : Point (n + 1) a.len), z.2 ∈ R →
        (z ∈ σ.family.total ↔ (collarShear n z.1, z.2) ∈ σ.family.total) := fun R hR ↦ by
      by_cases hs : c p.1.2 ∈ closure R
      · obtain ⟨_, _, _, π, v, q, hπ, hinj, hRv, hcol, hq₁, hq₂⟩ := hpc R hR hs
        have h := hcol.eventually_of_piece hπ hinj q (by rwa [hq₁])
        rw [hq₁, hq₂] at h
        exact h.mono fun z hz hzR ↦ hz (hRv hzR)
      · exact (((isClosed_closure.preimage continuous_snd).isOpen_compl.eventually_mem
          (show ((p.1.1, c p.1.2) : Point (n + 1) a.len) ∈ (Prod.snd ⁻¹' closure R)ᶜ from hs))).mono
            fun z hz hzR ↦ absurd (subset_closure hzR) hz
    have hc : Continuous fun z : Point (n + 1) b.len ↦ ((z.1, c z.2) : Point (n + 1) a.len) :=
      continuous_fst.prodMk (c.continuous.comp continuous_snd)
    filter_upwards [(hc.tendsto p.1).eventually ((I.eventually_all.2 hnear).and
        ((continuous_snd.tendsto _).eventually hI)), hρ.eventually p.1 p.2,
      (tendsto_collarShear n hp).eventually (hρ.eventually p.1 p.2)] with z hz h₁ h₂
    obtain ⟨R, hR, hzR⟩ := hz.2 ⟨_, rfl⟩
    exact ⟨fun hm ↦ h₂ ((hz.1 R hR hzR).1 (hρ.mem_total _ hm)),
      fun hm ↦ h₁ ((hz.1 R hR hzR).2 (hρ.mem_total _ hm))⟩

/-- A family has a collar when a piece over an embedded neighbourhood of each parameter has one
with the wall points there. -/
theorem HasCollar.of_pieces
    (h : ∀ p : σ.family.total, p.1.1.1 0 = 0 →
      ∃ (m₁ : ℕ) (k₁ : Fin (n + 1) → ℕ) (e : SimplexCategory)
        (π : StructuredFamily (fieldStructure (labelType (n + 1) L)) m₁ k₁ e)
        (v : C(Canon.TopologicalSimplex e.len, Canon.TopologicalSimplex a.len))
        (q : π.family.total),
        Stage.IsPiece 0 σ π v ∧ Function.Injective v ∧ range v ∈ 𝓝 p.1.2 ∧ HasCollar π ∧
          q.1.1 = p.1.1 ∧ v q.1.2 = p.1.2) :
    HasCollar σ := by
  refine HasCollar.of_cover (Stage.IsPiece.refl 0 σ) fun p hp ↦ ?_
  obtain ⟨m₁, k₁, e, π, v, q, hπ, hinj, hnhds, hcol, hq₁, hq₂⟩ := h p hp
  refine ⟨{range v}, (Filter.eventually_of_mem hnhds fun s hs _ ↦
    ⟨range v, Finset.mem_singleton_self _, hs⟩ :
      ∀ᶠ s in 𝓝 p.1.2, s ∈ range (ContinuousMap.id _) → ∃ R ∈ ({range v} : Finset _), s ∈ R),
    fun R hR _ ↦ ⟨m₁, k₁, e, π, v, q, hπ, hinj, (Finset.mem_singleton.1 hR).le, hcol, hq₁, hq₂⟩⟩

/-- A shrunk simplex is embedded. -/
theorem injective_shrinkTo {l : ℕ} (s : Canon.TopologicalSimplex l) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε ≤ 1) : Function.Injective (Local.shrinkTo s ε h₀.le h₁) := fun x y h ↦ by
  refine Subtype.ext (funext fun j ↦ ?_)
  have := congrArg (fun z : Canon.TopologicalSimplex l ↦ z.1 j) h
  simpa [Local.shrinkTo, h₀.ne'] using this

/-- A shrunk simplex is a neighbourhood of its centre, which is the image of itself. -/
theorem range_shrinkTo_mem_nhds {l : ℕ} (s : Canon.TopologicalSimplex l) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε ≤ 1) : range (Local.shrinkTo s ε h₀.le h₁) ∈ 𝓝 s ∧
      Local.shrinkTo s ε h₀.le h₁ s = s := by
  obtain ⟨O, hO, hs, hfac⟩ :=
    Local.exists_nhds_factor_shrinkTo s h₀ h₁ isOpen_univ (mem_univ s)
  refine ⟨mem_of_superset (hO.mem_nhds hs) fun t ht ↦ ?_, Subtype.ext (funext fun j ↦ ?_)⟩
  · obtain ⟨v, -, hv⟩ := hfac (ContinuousMap.const (Canon.TopologicalSimplex 0) t)
      (by rintro _ ⟨_, rfl⟩; exact ht)
    exact ⟨v (stdSimplex.vertex 0), ContinuousMap.congr_fun hv _⟩
  · change (1 - ε) * s.1 j + ε * s.1 j = s.1 j
    ring

/-- The collar is decided near each parameter. -/
theorem isLocalInParameter_collarSub :
    Tower.IsLocalInParameter (collarSub n L) := by
  intro d l x h
  let xs : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ (SimplexCategory.mk l) := x
  refine HasCollar.of_pieces (σ := xs) fun p hp ↦ ?_
  obtain ⟨O, hO, hs, hu⟩ := h p.1.2
  obtain ⟨ε, h₀, h₁, hε⟩ := Local.exists_shrinkTo_subset p.1.2 (hO.mem_nhds hs)
  let v := Local.shrinkTo p.1.2 ε h₀.le h₁
  obtain ⟨hnhds, hv⟩ := range_shrinkTo_mem_nhds p.1.2 h₀ h₁
  let π := DimensionOne.pullField (a := SimplexCategory.mk l) v xs
  have hq : ((p.1.1, p.1.2) : Point (n + 1) l) ∈ π.family.total := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    refine mem_iUnion.2 ⟨β, ?_⟩
    change (p.1.1, v p.1.2) ∈ xs.family.part β
    rwa [hv]
  exact ⟨_, _, _, π, v, ⟨_, hq⟩, Stage.isPiece_pullField 0 xs v, injective_shrinkTo _ h₀ h₁,
    hnhds, hu v hε, rfl, hv⟩

/-- Near a parameter each point of a member of the next stage lies in a slab in the subdiagram
over a shrunk simplex of parameters. -/
theorem exists_slab_of_mem_nextStage {D : FieldType n} {Y : Local.Sub (Opens.fieldBord D)}
    {j : Fin n} {d : Local.Index n} {l : ℕ} {x : ((Opens.fieldBord D).obj d) _⦋l⦌}
    (h : (Stage.nextStage Y j).Mem x)
    (p : (StructuredFamily.family
      (x : StructuredFamily (fieldStructure D) _ _ ⦋l⦌)).total) :
    ∃ (d' : Local.Index n) (τ : ((Opens.fieldBord D).obj d') _⦋l⦌)
      (v : C(Canon.TopologicalSimplex l, Canon.TopologicalSimplex l))
      (q : (StructuredFamily.family (τ : StructuredFamily (fieldStructure D) _ _ ⦋l⦌)).total),
      Y.Mem τ ∧ Stage.IsPiece j (x : StructuredFamily (fieldStructure D) _ _ ⦋l⦌)
        (τ : StructuredFamily (fieldStructure D) _ _ ⦋l⦌) v ∧
        Function.Injective v ∧ range v ∈ 𝓝 p.1.2 ∧ q.1.1 = p.1.1 ∧ v q.1.2 = p.1.2 := by
  classical
  obtain ⟨S, O, hO, hs, hu⟩ := h p.1.2
  obtain ⟨ε, h₀, h₁, hε⟩ := Local.exists_shrinkTo_subset p.1.2 (hO.mem_nhds hs)
  let v := Local.shrinkTo p.1.2 ε h₀.le h₁
  obtain ⟨hnhds, hv⟩ := range_shrinkTo_mem_nhds p.1.2 h₀ h₁
  let σ₀ : ((Opens.fieldBord D).obj d) _⦋l⦌ := (Stage.fieldPullbacks D).pull v x
  have hS : (Stage.validMarking Y j).Holds σ₀ S := hu v hε
  let ρ : StructuredFamily (fieldStructure D) _ _ ⦋l⦌ := Stage.insertFam hS
  have hρ : Stage.IsPiece j (x : StructuredFamily (fieldStructure D) _ _ ⦋l⦌) ρ v :=
    (Stage.isPiece_pullField (b := ⦋l⦌) (j : ℕ)
      (x : StructuredFamily (fieldStructure D) _ _ ⦋l⦌) v).trans (Stage.isPiece_insertFam hS)
  have hp : ((p.1.1, p.1.2) : Point n l) ∈ ρ.family.total := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    refine mem_iUnion.2 ⟨β, ?_⟩
    change (p.1.1, v p.1.2) ∈
      (StructuredFamily.family (x : StructuredFamily (fieldStructure D) _ _ ⦋l⦌)).part β
    rwa [hv]
  let J := ρ.family.intervals j
  have hbox := ρ.family.isBordismFamily_total.mem_box _ hp j
  obtain ⟨e, e', hee, hnext, he, he'⟩ :=
    Tower.exists_neighbours (fun e ↦ J.lo e p.1.2) (fun e ↦ J.hi e p.1.2)
      (fun e ↦ J.lo_lt_hi e p.1.2) hbox.1 hbox.2
  let A := Cuts.insertLevel (StructuredFamily.family
    (σ₀ : StructuredFamily (fieldStructure D) _ _ _)) (Cuts.single j S)
  obtain ⟨g, hg₀, hg₁, hgid⟩ := Stage.exists_clampLevels (k := A) j hee
  let f : (⦋l⦌ : SimplexCategory) ⟶ ⦋l⦌ := 𝟙 _
  let τ := StructuredFamily.reindex ρ some g f
  have hid : ∀ s, TopologicalSimplex.map f s = s := fun s ↦ by
    simp [f, TopologicalSimplex.map_id]
  have hends : ∀ i s, (τ.family.intervals i).lo 0 s = (ρ.family.intervals i).lo (g i 0) s ∧
      (τ.family.intervals i).hi (Fin.last _) s =
        (ρ.family.intervals i).hi (g i (Fin.last _)) s := fun i s ↦ by
    change (ρ.family.intervals i).lo (g i 0) (TopologicalSimplex.map f s) = _ ∧
      (ρ.family.intervals i).hi (g i (Fin.last _)) (TopologicalSimplex.map f s) = _
    rw [hid]
    exact ⟨rfl, rfl⟩
  have hτρ : Stage.IsPiece j ρ τ (ContinuousMap.id _) := by
    have := Stage.isPiece_reindex (j : ℕ) ρ some g f
    rwa [show TopologicalSimplex.map f = ContinuousMap.id _ from ContinuousMap.ext hid] at this
  have hq : ((p.1.1, p.1.2) : Point n l) ∈ τ.family.total := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    refine mem_iUnion.2 ⟨β, fun i ↦ ?_, β, rfl, ?_⟩
    · change (τ.family.intervals i).lo 0 p.1.2 < p.1.1.2 i ∧
        p.1.1.2 i < (τ.family.intervals i).hi (Fin.last _) p.1.2
      rw [(hends i p.1.2).1, (hends i p.1.2).2]
      rcases eq_or_ne i j with rfl | hi
      · rw [hg₀, hg₁]
        exact ⟨he, he'⟩
      · rw [hgid i hi]
        exact ρ.family.isBordismFamily_total.mem_box _ hp i
    · rw [hid]
      exact hβ
  refine ⟨(d.1, op fun i ↦ SimplexCategory.mk (A i)), τ, v, ⟨_, hq⟩, ?_,
    by simpa using hρ.trans hτρ, injective_shrinkTo _ h₀ h₁, hnhds, rfl, hv⟩
  refine (Stage.slabMarking_insertFam hS).2 e e' hee hnext
    (d' := (d.1, op fun i ↦ SimplexCategory.mk (A i))) (L' := op ⦋l⦌) τ
    (ContinuousMap.id _) hτρ fun s ↦ ?_
  rw [(hends j s).1, (hends j s).2, hg₀, hg₁]
  simp [ρ]

/-- **Slabs decide the collar.** A tower of stages over bordisms with collars has collars. -/
theorem stageTower_le_collarSub {Y : Local.Sub (Opens.fieldBord (labelType (n + 1) L))}
    (hY : Y ≤ collarSub n L) : ∀ j, Stage.stageTower Y j ≤ collarSub n L := by
  intro j
  induction j with
  | zero => exact hY
  | succ j ih =>
    rcases lt_or_ge j (n + 1) with hj | hj
    · rw [Stage.stageTower_succ hj]
      intro d l x hx
      refine HasCollar.of_pieces fun p _ ↦ ?_
      obtain ⟨d', τ, v, q, hτ, hpiece, hinj, hnhds, hq₁, hq₂⟩ :=
        exists_slab_of_mem_nextStage (l := l.unop.len) hx p
      exact ⟨_, _, _, _, v, q, hpiece.mono (Nat.zero_le _), hinj, hnhds, ih _ hτ, hq₁, hq₂⟩
    · rw [show Stage.stageTower Y (j + 1) = Stage.stageTower Y j from dif_neg (not_lt.2 hj)]
      exact ih

end CobordismProgram.Collar
