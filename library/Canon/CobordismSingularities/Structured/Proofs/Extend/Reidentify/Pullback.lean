import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Automorphism
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Band

/-!
# Bordisms pulled back along automorphisms that commute with the bands

Automorphisms of the vectors of all strata of a flat bordism that carry the moved vectors of every
wall to those of the wall, at the same radial coordinates, give new values and new identifications
with the same points.  The result is a flat bordism.

## Main definitions

* `CobordismSingularities.Extend.IsBandAut w p M`: such automorphisms.
* `CobordismSingularities.Extend.IsPulledBack p M G W`: the new strata and identifications.

## Main results

* `CobordismSingularities.Extend.exists_pullTuple`: they form a flat bordism.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k}

/-- The point and vector, times included, of an entry of a wall. -/
def wallEntryVector (u : WallGraph n l) : FamilyVector n l :=
  ((u.2.1, u.1.1.1.2), (u.2.2, u.1.1.2.2))

/-- Automorphisms of the vectors of the strata that carry the bands of width `w` of every wall
into themselves over those of the strata beneath, the walls onto the walls. -/
structure IsBandAut (w : ℝ) (p : X.Tuple m K l)
    (M : Fin (k + 1) → Fin m → FamilyVector n l → FamilyVector n l) : Prop where
  aut : ∀ j β, IsFibreAut (Prod.fst '' p.strata j β) (M j β)
  mapsTo : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m), ∀ q ∈ wallSource p i j β,
    ∃ q' ∈ wallSource p i j β, q'.1 = M i.succ β q.1 ∧ ∀ a b : ℝ, 0 ≤ a → a < w →
      M (j.castLE (Nat.succ_le_succ i.isLt.le)) β (bandVector p i j β q a b) =
        bandVector p i j β q' a b
  surjOn : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m), ∀ q' ∈ wallSource p i j β,
    ∃ q ∈ wallSource p i j β,
      M (j.castLE (Nat.succ_le_succ i.isLt.le)) β (wallImage p i j β q) = wallImage p i j β q'

/-- The strata with the values read after the automorphisms and the identifications that go with
them. -/
structure IsPulledBack (p : X.Tuple m K l)
    (M : Fin (k + 1) → Fin m → FamilyVector n l → FamilyVector n l)
    (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l))
    (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)) : Prop where
  strata : ∀ j β z, z ∈ G j β ↔
    z.1 ∈ Prod.fst '' p.strata j β ∧ (M j β z.1, z.2) ∈ p.strata j β
  walls : ∀ i j β u, u ∈ W i j β ↔
    u.1.1 ∈ Prod.fst '' p.strata i.succ β ∧ wallEntryVector u ∈ wallVectors p i j β ∧
      ((M i.succ β u.1.1, u.1.2),
        ((M (j.castLE (Nat.succ_le_succ i.isLt.le)) β (wallEntryVector u)).1.1,
          (M (j.castLE (Nat.succ_le_succ i.isLt.le)) β (wallEntryVector u)).2.1)) ∈ p.walls i j β

variable {W w : ℝ} {p : X.Tuple m K l}
  {M : Fin (k + 1) → Fin m → FamilyVector n l → FamilyVector n l}
  {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
  {Wl : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)}
  {i : Fin k} {j : Fin ((i : ℕ) + 1)} {β : Fin m}

/-- A linear function on a linear family of pairs extends to a linear map. -/
theorem exists_linearMap_of_smul_add {V V' : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {S : Set V} {f : V → V'}
    (h : ∀ v ∈ S, ∀ v' ∈ S, ∀ a a' : ℝ,
      a • v + a' • v' ∈ S ∧ f (a • v + a' • v') = a • f v + a' • f v') :
    ∃ L : V →ₗ[ℝ] V', ∀ v ∈ S, f v = L v := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, fun v hv => hv.elim⟩
  let T : Submodule ℝ V :=
    { carrier := S
      add_mem' := fun {v v'} hv hv' => by simpa using (h v hv v' hv' 1 1).1
      zero_mem' := by simpa using (h v₀ hv₀ v₀ hv₀ 0 0).1
      smul_mem' := fun a v hv => by simpa using (h v hv v hv a 0).1 }
  let g : T →ₗ[ℝ] V' :=
    { toFun := fun v => f v
      map_add' := fun v v' => by simpa using (h v v.2 v' v'.2 1 1).2
      map_smul' := fun a v => by simpa using (h v v.2 v v.2 a 0).2 }
  obtain ⟨L, hL⟩ := g.exists_extend
  exact ⟨L, fun v hv => (LinearMap.congr_fun hL ⟨v, hv⟩).symm⟩

/-- The entries of a pulled back wall: the old points over new vectors of the link. -/
theorem exists_of_mem_pullWall (hB : IsBandAut w p M) (hw : 0 < w)
    (hreg : IsRegularLink X i j) (hP : IsPulledBack p M G Wl) {u : WallGraph n l}
    (hu : u ∈ Wl i j β) :
    ∃ q ∈ wallSource p i j β, q.1 = u.1.1 ∧ u.2 = wallFun p i j β q ∧
      wallEntryVector u = wallImage p i j β q ∧
      (M i.succ β u.1.1, u.1.2) ∈ wallSource p i j β ∧ ∀ a b : ℝ, 0 ≤ a → a < w →
        M (j.castLE (Nat.succ_le_succ i.isLt.le)) β (bandVector p i j β q a b) =
          bandVector p i j β (M i.succ β u.1.1, u.1.2) a b := by
  obtain ⟨hu1, hu2, hu3⟩ := (hP.walls i j β u).1 hu
  obtain ⟨hsrc, hfun⟩ := mem_walls_iff.1 hu3
  rw [← wallImage_image hreg] at hu2
  obtain ⟨q, hq, hqu⟩ := hu2
  obtain ⟨q', hq', hq'1, hband⟩ := hB.mapsTo i j β q hq
  have him := hband 0 0 le_rfl hw
  rw [bandVector_zero hq, bandVector_zero hq'] at him
  obtain ⟨ht, htv⟩ := (hB.aut i.succ β).time _ hu1
  have he : q' = (M i.succ β u.1.1, u.1.2) := by
    refine injOn_wallImage hq' hsrc ?_
    rw [← him, hqu]
    refine Prod.ext (Prod.ext (congrArg Prod.fst hfun).symm ?_)
      (Prod.ext (congrArg Prod.snd hfun).symm ?_)
    · rw [← hqu, him]
      exact ((congrArg (fun y => y.1.2) him).symm.trans
        (((hB.aut _ β).time _ (by
          rw [← bandVector_zero hq]
          obtain ⟨z, hz, -⟩ := mem_wallSource_iff.1 hq
          exact ((wallImage_image hreg).le ⟨q, hq, (bandVector_zero hq).symm⟩).1)).1.trans
            ((congrArg (fun y => y.1.2) hqu).trans ht.symm)))
    · rw [← hqu, him]
      exact ((congrArg (fun y => y.2.2) him).symm.trans
        (((hB.aut _ β).time _ (by
          rw [← bandVector_zero hq]
          exact ((wallImage_image hreg).le ⟨q, hq, (bandVector_zero hq).symm⟩).1)).2.trans
            ((congrArg (fun y => y.2.2) hqu).trans htv.symm)))
  refine ⟨q, hq, ?_, ?_, hqu.symm, hsrc, fun a b ha haw => he ▸ hband a b ha haw⟩
  · obtain ⟨zS, hS, hS1, -⟩ := mem_wallSource_iff.1 hq
    exact (hB.aut i.succ β).bijOn.injOn ⟨zS, hS, hS1⟩ hu1
      (hq'1.symm.trans (congrArg Prod.fst he))
  · exact Prod.ext (congrArg (fun y : FamilyVector n l => y.1.1) hqu).symm
      (congrArg (fun y : FamilyVector n l => y.2.1) hqu).symm

/-- Every old vector of a wall gives an entry of the pulled back wall. -/
theorem mem_pullWall (hB : IsBandAut w p M) (hw : 0 < w) (hreg : IsRegularLink X i j)
    (hP : IsPulledBack p M G Wl) {q q' : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i j β) (hq' : q' ∈ wallSource p i j β)
    (him : M (j.castLE (Nat.succ_le_succ i.isLt.le)) β (wallImage p i j β q) =
      wallImage p i j β q') :
    q'.1 = M i.succ β q.1 ∧ ((q.1, q'.2), wallFun p i j β q) ∈ Wl i j β := by
  obtain ⟨q'', hq'', hq''1, hband⟩ := hB.mapsTo i j β q hq
  have h0 := hband 0 0 le_rfl hw
  rw [bandVector_zero hq, bandVector_zero hq'', him] at h0
  obtain rfl : q' = q'' := injOn_wallImage hq' hq'' h0
  obtain ⟨zS, hS, hS1, -⟩ := mem_wallSource_iff.1 hq
  refine ⟨hq''1, (hP.walls i j β _).2 ⟨⟨zS, hS, hS1⟩,
    (wallImage_image hreg).le ⟨q, hq, rfl⟩, ?_⟩⟩
  show ((M i.succ β q.1, q'.2), _) ∈ _
  rw [show (M i.succ β q.1, q'.2) = q' from Prod.ext hq''1.symm rfl,
    show wallEntryVector ((q.1, q'.2), wallFun p i j β q) = wallImage p i j β q from rfl, him]
  exact mem_walls_iff.2 ⟨hq', rfl⟩

/-- The pairs on which a pulled back wall is given. -/
theorem mem_wallDomain_pullback_iff (hP : IsPulledBack p M G Wl)
    {q : FamilyVector n l × PointVector} :
    q ∈ X.wallDomain i j (G i.succ β) ↔
      q.1 ∈ Prod.fst '' p.strata i.succ β ∧ (M i.succ β q.1, q.2) ∈ wallSource p i j β := by
  constructor
  · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
    obtain ⟨h1, h2⟩ := (hP.strata _ _ _).1 hS
    exact ⟨h1, _, h2, zE, hE, hx, rfl⟩
  · rintro ⟨h1, zS, hS, zE, hE, hx, he⟩
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
    refine ⟨(q.1, zS.2), (hP.strata _ _ _).2 ⟨h1, ?_⟩, zE, hE, hx, Prod.ext rfl e2⟩
    show (M i.succ β q.1, zS.2) ∈ _
    rw [show M i.succ β q.1 = zS.1 from e1]
    exact hS

/-- The pulled back identifications are ones. -/
theorem isWallMap_pullWall (hB : IsBandAut w p M) (hw : 0 < w) (hreg : IsRegularLink X i j)
    (hP : IsPulledBack p M G Wl)
    (hsm : ∀ q₁ ∈ X.wallDomain i j (G i.succ β), ∃ U : Set (TotalInf n l), IsOpen U ∧
      q₁.1.1 ∈ U ∧ ∃ (r r' : ℕ) (Ψ : TotalInf n l → (Fin r → ℝ) → (Fin r' → ℝ)),
        IsSmoothFamily U Ψ ∧ ∀ q ∈ wallSource p i j β, q.1.1 ∈ U → q.1.2 = 0 →
          ∀ q' ∈ wallSource p i j β,
            M (j.castLE (Nat.succ_le_succ i.isLt.le)) β (wallImage p i j β q) =
              wallImage p i j β q' →
            ∃ e u : Fin r → ℝ, q'.2 = (extendZero r e, extendZero r u) ∧
              wallFun p i j β q =
                (extendZero r' (Ψ q.1.1 e), extendZero r' (fderiv ℝ (Ψ q.1.1) e u))) :
    IsWallMap k i (X.wallDomain i j (G i.succ β)) (Wl i j β) := by
  set jk := j.castLE (Nat.succ_le_succ i.isLt.le) with hjk
  obtain ⟨N, hN, hNM⟩ := (hB.aut jk β).exists_inverse (p.2.1 jk)
  let lift : FamilyVector n l × PointVector → FamilyVector n l × PointVector :=
    fun q => (M i.succ β q.1, q.2)
  let T : FamilyVector n l × PointVector → PointVector := fun q =>
    ((N (wallImage p i j β (lift q))).1.1, (N (wallImage p i j β (lift q))).2.1)
  set D := X.wallDomain i j (G i.succ β) with hD
  have hV : ∀ {q}, q ∈ wallSource p i j β →
      wallImage p i j β q ∈ Prod.fst '' p.strata jk β := fun hq =>
    ((wallImage_image hreg).le ⟨_, hq, rfl⟩).1
  have hDV : ∀ {q}, q ∈ D → q.1 ∈ Prod.fst '' p.strata i.succ β ∧ lift q ∈ wallSource p i j β :=
    fun hq => (mem_wallDomain_pullback_iff hP).1 hq
  have hold : ∀ q ∈ D, ∃ q₀ ∈ wallSource p i j β, q₀.1 = q.1 ∧
      M jk β (wallImage p i j β q₀) = wallImage p i j β (lift q) ∧
      N (wallImage p i j β (lift q)) = wallImage p i j β q₀ ∧
      (q, wallFun p i j β q₀) ∈ Wl i j β := by
    intro q hq
    obtain ⟨h1, h2⟩ := hDV hq
    obtain ⟨q₀, hq₀, him⟩ := hB.surjOn i j β _ h2
    obtain ⟨e1, hmem⟩ := mem_pullWall hB hw hreg hP hq₀ h2 him
    obtain ⟨zS, hS, hS1, -⟩ := mem_wallSource_iff.1 hq₀
    have e : q₀.1 = q.1 := (hB.aut i.succ β).bijOn.injOn ⟨zS, hS, hS1⟩ h1 e1.symm
    refine ⟨q₀, hq₀, e, him, ?_, ?_⟩
    · rw [← him, (hNM _ (hV hq₀)).1]
    · rw [show (q₀.1, (lift q).2) = q from Prod.ext e rfl] at hmem
      exact hmem
  have hT : ∀ q ∈ D, ∀ q₀, N (wallImage p i j β (lift q)) = wallImage p i j β q₀ →
      T q = wallFun p i j β q₀ := fun q _ q₀ h => by
    simp only [T, h]
    rfl
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext u
    constructor
    · intro hu
      obtain ⟨q, hq, h1, h2, -, hsrc, hband⟩ := exists_of_mem_pullWall hB hw hreg hP hu
      have him := hband 0 0 le_rfl hw
      rw [bandVector_zero hq, bandVector_zero hsrc] at him
      obtain ⟨zS, hS, hS1, -⟩ := mem_wallSource_iff.1 hq
      have hu' : u.1 ∈ D := (mem_wallDomain_pullback_iff hP).2 ⟨h1 ▸ ⟨zS, hS, hS1⟩, hsrc⟩
      refine ⟨u.1, hu', Prod.ext rfl ?_⟩
      show T u.1 = u.2
      rw [hT _ hu' q (by rw [← him, (hNM _ (hV hq)).1]), h2]
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨q₀, -, -, -, hN₀, hmem⟩ := hold q hq
      show (q, T q) ∈ _
      rw [hT q hq q₀ hN₀]
      exact hmem
  · have hlift : ContinuousOn lift D := (((hB.aut i.succ β).continuousOn.comp
      continuous_fst.continuousOn fun q hq => (hDV hq).1).prodMk continuous_snd.continuousOn)
    have hwi : ContinuousOn (wallImage p i j β) (wallSource p i j β) :=
      ((continuous_fst.comp_continuousOn continuousOn_wallFun).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_fst)).continuousOn).prodMk
        ((continuous_snd.comp_continuousOn continuousOn_wallFun).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn)
    have hc := hN.continuousOn.comp (hwi.comp hlift fun q hq => (hDV hq).2)
      fun q hq => hV (hDV hq).2
    exact ((continuous_fst.comp continuous_fst).comp_continuousOn hc).prodMk
      ((continuous_fst.comp continuous_snd).comp_continuousOn hc)
  · intro q hq q' hq' he
    obtain ⟨q₀, hq₀, e1, him, hN₀, -⟩ := hold q hq
    obtain ⟨q₁, hq₁, e1', him', hN₁, -⟩ := hold q' hq'
    obtain ⟨h1, h2, h3⟩ : T q = T q' ∧ q₀.1.1.2 = q₁.1.1.2 ∧ q₀.1.2.2 = q₁.1.2.2 :=
      ⟨congrArg Prod.fst he, by rw [e1, e1']; exact (congrArg (fun x => x.2.1) he :),
        by rw [e1, e1']; exact (congrArg (fun x => x.2.2) he :)⟩
    rw [hT q hq q₀ hN₀, hT q' hq' q₁ hN₁] at h1
    have h01 : q₀ = q₁ := injOn_wallImage hq₀ hq₁
      (Prod.ext (Prod.ext (congrArg Prod.fst h1 :) h2) (Prod.ext (congrArg Prod.snd h1 :) h3))
    subst h01
    have hl := injOn_wallImage (hDV hq).2 (hDV hq').2 (him.symm.trans him')
    exact Prod.ext (e1.symm.trans e1') (congrArg Prod.snd hl :)
  · intro q hq
    obtain ⟨q₀, hq₀, e1, -, hN₀, -⟩ := hold q hq
    rw [hT q hq q₀ hN₀, ← e1]
    exact wallFun_proj hq₀
  · intro q hq q' hq' h1 h2
    have hM1 := (hB.aut i.succ β).fst_eq _ (hDV hq).1 _ (hDV hq').1 h1
    have hpt : (wallImage p i j β (lift q)).1 = (wallImage p i j β (lift q')).1 :=
      Prod.ext (wallFun_fst_eq (hDV hq).2 (hDV hq').2 hM1 h2) (congrArg Prod.snd hM1 :)
    exact (congrArg Prod.fst (hN.fst_eq _ (hV (hDV hq).2) _ (hV (hDV hq').2) hpt) :)
  · intro s e
    let S : Set (((ℕ → ℝ) × (Fin n → ℝ)) × (ℕ → ℝ)) := {v | ((s, v.1), (e, v.2)) ∈ D}
    suffices h : ∀ v ∈ S, ∀ v' ∈ S, ∀ a a' : ℝ, a • v + a' • v' ∈ S ∧
        (T ((s, (a • v + a' • v').1), (e, (a • v + a' • v').2))).2 =
          a • (T ((s, v.1), (e, v.2))).2 + a' • (T ((s, v'.1), (e, v'.2))).2 by
      obtain ⟨L, hL⟩ := exists_linearMap_of_smul_add (S := S)
        (f := fun v => (T ((s, v.1), (e, v.2))).2) h
      refine ⟨L, fun q hq h1 h2 => ?_⟩
      have hqe : ((s, q.1.2), (e, q.2.2)) = q :=
        Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h2.symm rfl)
      rw [← hL (q.1.2, q.2.2) (show ((s, q.1.2), (e, q.2.2)) ∈ D by rw [hqe]; exact hq)]
      show _ = (T ((s, q.1.2), (e, q.2.2))).2
      rw [hqe]
    intro v hv v' hv' a a'
    obtain ⟨h1, h2⟩ := hDV hv
    obtain ⟨h1', h2'⟩ := hDV hv'
    have hpt : (M i.succ β (s, v.1)).1 = (M i.succ β (s, v'.1)).1 :=
      (hB.aut i.succ β).fst_eq _ h1 _ h1' rfl
    obtain ⟨h3, h4⟩ := wallFun_smul_add hreg h2 h2' hpt rfl a a'
    obtain ⟨z, hz, hze⟩ := h1
    obtain ⟨z', hz', hze'⟩ := h1'
    have hzz : z.1.1 = z'.1.1 := by rw [hze, hze']
    obtain ⟨_, _, _, -, -, hz''⟩ := exists_smul_add (p.2.1 i.succ) β hz hz' hzz a a'
    have hs : ((s, a • v.1 + a' • v'.1) : FamilyVector n l) ∈ Prod.fst '' p.strata i.succ β := by
      refine ⟨_, hz'', ?_⟩
      rw [show z.1.1 = s from congrArg Prod.fst hze, show z.1.2 = v.1 from congrArg Prod.snd hze,
        show z'.1.2 = v'.1 from congrArg Prod.snd hze']
    have hMs : M i.succ β (s, a • v.1 + a' • v'.1) = ((M i.succ β (s, v.1)).1,
        a • (M i.succ β (s, v.1)).2 + a' • (M i.succ β (s, v'.1)).2) :=
      Prod.ext ((hB.aut i.succ β).fst_eq _ hs _ ⟨z, hz, hze⟩ rfl)
        ((hB.aut i.succ β).linear _ ⟨z, hz, hze⟩ _ ⟨z', hz', hze'⟩ rfl a a')
    have hmem : a • v + a' • v' ∈ S := (mem_wallDomain_pullback_iff hP).2 ⟨hs, by
      show (M i.succ β (s, a • v.1 + a' • v'.1), (e, a • v.2 + a' • v'.2)) ∈ _
      rw [hMs]
      exact h3⟩
    refine ⟨hmem, ?_⟩
    have himg : wallImage p i j β (lift ((s, (a • v + a' • v').1), (e, (a • v + a' • v').2))) =
        ((wallImage p i j β (lift ((s, v.1), (e, v.2)))).1,
          a • (wallImage p i j β (lift ((s, v.1), (e, v.2)))).2 +
            a' • (wallImage p i j β (lift ((s, v'.1), (e, v'.2)))).2) := by
      show wallImage p i j β (M i.succ β (s, a • v.1 + a' • v'.1), (e, a • v.2 + a' • v'.2)) = _
      rw [hMs]
      exact Prod.ext (Prod.ext (congrArg Prod.fst h4 :) rfl)
        (Prod.ext (congrArg Prod.snd h4 :) rfl)
    have hpt' : (wallImage p i j β (lift ((s, v.1), (e, v.2)))).1 =
        (wallImage p i j β (lift ((s, v'.1), (e, v'.2)))).1 :=
      Prod.ext (wallFun_fst_eq h2 h2' hpt rfl) (congrArg Prod.snd hpt :)
    exact (congrArg (fun y : (ℕ → ℝ) × (Fin n → ℝ) => y.1) ((congrArg (fun y => (N y).2) himg).trans
      (hN.linear _ (hV h2) _ (hV h2') hpt' a a')) :)
  · intro q₁ hq₁
    obtain ⟨U, hU, hU₁, r, r', Ψ, hΨ, hr⟩ := hsm q₁ hq₁
    refine ⟨U, hU, hU₁, r, r', Ψ, hΨ, fun q hq hqU h0 => ?_⟩
    obtain ⟨q₀, hq₀, e1, him, hN₀, -⟩ := hold q hq
    obtain ⟨e, u, he, hval⟩ :=
      hr q₀ hq₀ (by rw [e1]; exact hqU) (by rw [e1]; exact h0) _ (hDV hq).2 him
    exact ⟨e, u, he, by rw [hT q hq q₀ hN₀, hval, e1]⟩

/-- The pulled back bordism is collared. -/
theorem isCollared_pullback (hflat : IsFlat W p) (hB : IsBandAut w p M) (hw : 0 < w) (hle : w ≤ W)
    (hreg : IsRegularLink X i j) (hP : IsPulledBack p M G Wl) :
    X.IsCollared i j (fun _ : (Fin n → ℝ) × ExtSimplex l => w) (G i.succ β)
      (G (j.castLE (Nat.succ_le_succ i.isLt.le)) β) (Wl i j β) := by
  intro z hz
  constructor
  · intro hzG
    obtain ⟨hzV, hzM⟩ := (hP.strata _ _ _).1 hzG
    obtain ⟨q, hq, ha, hze⟩ := exists_eq_bandVector hflat hzV (lt_of_lt_of_le hz hle)
    obtain ⟨q', hq', e1, hband⟩ := hB.mapsTo i j β q hq
    rw [hze, hband _ _ ha hz] at hzM
    obtain ⟨zS', hS', hS1, hlink⟩ :=
      (mem_strata_bandVector_iff hflat hq' ha (lt_of_lt_of_le hz hle)).1 hzM
    have him := hband 0 0 le_rfl hw
    rw [bandVector_zero hq, bandVector_zero hq'] at him
    obtain ⟨zS₀, hS₀, hS01, -⟩ := mem_wallSource_iff.1 hq
    refine ⟨(q.1, zS'.2), (hP.strata _ _ _).2 ⟨⟨zS₀, hS₀, hS01⟩, ?_⟩, _, hlink,
      wallFun p i j β q, (mem_pullWall hB hw hreg hP hq hq' him).2,
      z.1.1.1 (radialCoord k i), z.1.2.1 (radialCoord k i), ha, rfl, ?_, ?_, rfl⟩
    · show (M i.succ β q.1, zS'.2) ∈ _
      rw [← e1, ← hS1]
      exact hS'
    · exact congrArg Prod.fst (hze.trans (bandVector_eq hq _ _))
    · exact congrArg Prod.snd (hze.trans (bandVector_eq hq _ _))
  · rintro ⟨zS, hS, ⟨⟨e, c⟩, v'⟩, hE, y, hy, a, b, ha, hc, h1, h2, h3⟩
    change c = (b, zS.2) at hc
    subst hc
    obtain ⟨q, hq, hq1, hy2, -, hsrc, hband⟩ := exists_of_mem_pullWall hB hw hreg hP hy
    obtain ⟨-, hS'⟩ := (hP.strata _ _ _).1 hS
    change y = wallFun p i j β q at hy2
    subst hy2
    change q.1 = zS.1 at hq1
    have hze : z.1 = bandVector p i j β q a b := by
      rw [bandVector_eq hq, hq1]
      exact Prod.ext h1 h2
    have haw : a < w := by
      have := hz
      rwa [hze, (bandVector_radial q a b).1] at this
    refine (hP.strata _ _ _).2 ⟨hze ▸ bandVector_mem hflat hreg hq ha (haw.trans_le hle) b, ?_⟩
    rw [hze, hband a b ha haw, show z.2 = v' from h3]
    exact (mem_strata_bandVector_iff hflat hsrc ha (haw.trans_le hle)).2 ⟨_, hS', rfl, hE⟩

/-- The pulled back identifications agree at the corners with those inside the links. -/
theorem isNested_pullback (hflat : IsFlat W p) (hB : IsBandAut w p M) (hw : 0 < w) (hle : w ≤ W)
    (hreg : ∀ i j, IsRegularLink X i j) (hP : IsPulledBack p M G Wl) (i : Fin k)
    (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (β : Fin m) :
    X.IsNested i i' j (fun _ : (Fin n → ℝ) × ExtSimplex l => w) (G i.succ β)
      (Wl i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β) (Wl i i'.succ β)
      (Wl (i'.castLE i.isLt.le) j β) := by
  intro zS hS eS heS y e' p₂ p' a a' b b' ha haw ha' ha'w hv hy hp hp'
  obtain ⟨hSV, hS'⟩ := (hP.strata _ _ _).1 hS
  obtain ⟨q₁, hq₁, hq11, hy2, -, hsrc₁, hband₁⟩ := exists_of_mem_pullWall hB hw (hreg _ _) hP hy
  obtain ⟨q₂, hq₂, hq21, hp2, -, hsrc₂, hband₂⟩ := exists_of_mem_pullWall hB hw (hreg _ _) hP hp
  change q₁.1 = zS.1 at hq11
  change y = _ at hy2
  change p₂ = _ at hp2
  subst hy2 hp2
  dsimp only at hq21 hband₁ hband₂ hsrc₁ hsrc₂
  have hz : q₂.1 = bandVector p i i'.succ β q₁ a b := by
    rw [bandVector_eq hq₁, hq11]
    exact hq21
  -- the old corner
  set jk := (j.castLE (Nat.succ_le_succ i'.isLt.le)).castLE (Nat.succ_le_succ i.isLt.le)
  have hold := hflat.nested i i' j β (M i.succ β zS.1, zS.2) hS' eS heS
    (wallFun p i i'.succ β (M i.succ β zS.1, eS.1.1)) e'
    (wallFun p (i'.castLE i.isLt.le) j β
      (bandVector p i i'.succ β (M i.succ β zS.1, eS.1.1) a b, e'))
    p' a a' b b' ha (haw.trans_le hle) ha' (ha'w.trans_le hle) hv
    (mem_walls_iff.2 ⟨hsrc₁, rfl⟩)
  have hzM : M (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β q₂.1 =
      bandVector p i i'.succ β (M i.succ β zS.1, eS.1.1) a b := by
    rw [hz]
    exact hband₁ a b ha haw
  replace hsrc₂ : (bandVector p i i'.succ β (M i.succ β zS.1, eS.1.1) a b, e') ∈
      wallSource p (i'.castLE i.isLt.le) j β := by
    rw [← hzM]
    rw [hq21]
    exact hsrc₂
  have hw2 : ((((Pi.single (radialCoord k i) a + (wallFun p i i'.succ β (M i.succ β zS.1,
      eS.1.1)).1, (M i.succ β zS.1).1.2), (Pi.single (radialCoord k i) b +
      (wallFun p i i'.succ β (M i.succ β zS.1, eS.1.1)).2, (M i.succ β zS.1).2.2)), e'),
      wallFun p (i'.castLE i.isLt.le) j β
        (bandVector p i i'.succ β (M i.succ β zS.1, eS.1.1) a b, e')) ∈
      p.walls (i'.castLE i.isLt.le) j β := by
    rw [show ((Pi.single (radialCoord k i) a + (wallFun p i i'.succ β (M i.succ β zS.1,
      eS.1.1)).1, (M i.succ β zS.1).1.2), (Pi.single (radialCoord k i) b +
      (wallFun p i i'.succ β (M i.succ β zS.1, eS.1.1)).2, (M i.succ β zS.1).2.2)) =
        bandVector p i i'.succ β (M i.succ β zS.1, eS.1.1) a b from (bandVector_eq hsrc₁ a b).symm]
    exact mem_walls_iff.2 ⟨hsrc₂, rfl⟩
  obtain ⟨hsrc₃, h₃⟩ := mem_walls_iff.1 (hold hw2 hp')
  -- the moved vector of the inner wall lies in the band of the outer one
  have hr : radialCoord k i ≠ radialCoord k i' := by
    have := i'.isLt
    have := i.isLt
    unfold radialCoord
    omega
  have hmem := radialCoord_mem_stratumCoords i'.isLt i.isLt
  set B := bandVector p (i'.castLE i.isLt.le) j β q₂ a' b'
  have hBr : B.1.1 (radialCoord k i) = a ∧ B.2.1 (radialCoord k i) = b := by
    obtain ⟨h1, h2⟩ := bandVector_apply_of_mem (i := i'.castLE i.isLt.le) hq₂ a' b'
      (c := radialCoord k i) hmem hr
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> rw [hz]
    · exact (bandVector_radial q₁ a b).1
    · exact (bandVector_radial q₁ a b).2
  have hBV := bandVector_mem hflat (hreg _ _) hq₂ ha' (ha'w.trans_le hle) b'
  obtain ⟨q₃, hq₃, -, hB3⟩ := exists_eq_bandVector (i := i)
    (j := j.castLE (Nat.succ_le_succ i'.isLt.le)) hflat hBV
    (hBr.1.trans_lt (haw.trans_le hle))
  rw [hBr.1, hBr.2] at hB3
  obtain ⟨q₃', hq₃', hq₃'1, hband₃⟩ := hB.mapsTo i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β q₃ hq₃
  have key : bandVector p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β q₃' a b =
      bandVector p (i'.castLE i.isLt.le) j β
        (bandVector p i i'.succ β (M i.succ β zS.1, eS.1.1) a b, e') a' b' := by
    rw [← hband₃ a b ha haw, ← hB3, ← hzM]
    refine (hband₂ a' b' ha' ha'w).trans ?_
    rw [hq21]
    rfl
  have e3 : q₃' = (M i.succ β zS.1, (Pi.single (radialCoord i i') a' + p'.1,
      Pi.single (radialCoord i i') b' + p'.2)) := by
    refine injOn_wallImage hq₃' hsrc₃ ?_
    rw [← bandVector_zero hq₃', ← setCoord_bandVector q₃' a b 0 0, key, bandVector_eq hsrc₂]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · show update _ (radialCoord k i) 0 = (wallFun p i _ β _).1
      rw [h₃]
      funext c
      rcases eq_or_ne c (radialCoord k i) with rfl | hc
      · rw [update_self]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hr, Pi.single_eq_same, zero_add]
        rw [(by
          have := (bandVector_apply_of_mem (i := i'.castLE i.isLt.le) hsrc₂ 0 0 hmem hr).1
          rw [bandVector_zero hsrc₂] at this
          exact this.trans (bandVector_radial (i := i) _ a b).1 :
            (wallFun p (i'.castLE i.isLt.le) j β _).1 (radialCoord k i) = a), sub_self]
      · simp only [update_of_ne hc, Pi.sub_apply, Pi.single_eq_of_ne hc, sub_zero]
        rfl
    · rfl
    · show update _ (radialCoord k i) 0 = (wallFun p i _ β _).2
      rw [h₃]
      funext c
      rcases eq_or_ne c (radialCoord k i) with rfl | hc
      · rw [update_self]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hr, Pi.single_eq_same, zero_add]
        rw [(by
          have := (bandVector_apply_of_mem (i := i'.castLE i.isLt.le) hsrc₂ 0 0 hmem hr).2
          rw [bandVector_zero hsrc₂] at this
          exact this.trans (bandVector_radial (i := i) _ a b).2 :
            (wallFun p (i'.castLE i.isLt.le) j β _).2 (radialCoord k i) = b), sub_self]
      · simp only [update_of_ne hc, Pi.sub_apply, Pi.single_eq_of_ne hc, sub_zero]
        rfl
    · rfl
  obtain ⟨hq₃1, hnew⟩ := mem_pullWall hB hw (hreg _ _) hP hq₃ hq₃' (by
    have := hband₃ 0 0 le_rfl hw
    rwa [bandVector_zero hq₃, bandVector_zero hq₃'] at this)
  obtain ⟨zS₃, hS₃, hS31, -⟩ := mem_wallSource_iff.1 hq₃
  have e31 : q₃.1 = zS.1 := (hB.aut i.succ β).bijOn.injOn ⟨zS₃, hS₃, hS31⟩ hSV
    (hq₃1.symm.trans (congrArg Prod.fst e3))
  rw [e31, congrArg Prod.snd e3] at hnew
  have hfun : wallFun p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β q₃ =
      (Pi.single (radialCoord k i') a' + (wallFun p (i'.castLE i.isLt.le) j β q₂).1 -
          Pi.single (radialCoord k i) a,
        Pi.single (radialCoord k i') b' + (wallFun p (i'.castLE i.isLt.le) j β q₂).2 -
          Pi.single (radialCoord k i) b) := by
    have h := hB3.trans (bandVector_eq hq₃ a b)
    rw [bandVector_eq hq₂] at h
    refine Prod.ext ?_ ?_
    · rw [show (Pi.single (radialCoord k i') a' : ℕ → ℝ) +
        (wallFun p (i'.castLE i.isLt.le) j β q₂).1 = Pi.single (radialCoord k i) a +
          (wallFun p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β q₃).1 from
        congrArg (fun y : FamilyVector n l => y.1.1) h]
      rw [add_sub_cancel_left]
    · rw [show (Pi.single (radialCoord k i') b' : ℕ → ℝ) +
        (wallFun p (i'.castLE i.isLt.le) j β q₂).2 = Pi.single (radialCoord k i) b +
          (wallFun p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β q₃).2 from
        congrArg (fun y : FamilyVector n l => y.2.1) h]
      rw [add_sub_cancel_left]
  rw [hfun] at hnew
  exact hnew

/-- **A flat bordism pulled back along automorphisms that commute with the bands is flat.** -/
theorem exists_pullTuple (hflat : IsFlat W p) (hB : IsBandAut w p M) (hw : 0 < w) (hle : w ≤ W)
    (hreg : ∀ i j, IsRegularLink X i j) (hP : IsPulledBack p M G Wl)
    (hsm : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m),
      ∀ q₁ ∈ X.wallDomain i j (G i.succ β), ∃ U : Set (TotalInf n l), IsOpen U ∧ q₁.1.1 ∈ U ∧
        ∃ (r r' : ℕ) (Ψ : TotalInf n l → (Fin r → ℝ) → (Fin r' → ℝ)),
          IsSmoothFamily U Ψ ∧ ∀ q ∈ wallSource p i j β, q.1.1 ∈ U → q.1.2 = 0 →
            ∀ q' ∈ wallSource p i j β,
              M (j.castLE (Nat.succ_le_succ i.isLt.le)) β (wallImage p i j β q) =
                wallImage p i j β q' →
              ∃ e u : Fin r → ℝ, q'.2 = (extendZero r e, extendZero r u) ∧
                wallFun p i j β q =
                  (extendZero r' (Ψ q.1.1 e), extendZero r' (fderiv ℝ (Ψ q.1.1) e u))) :
    ∃ q : X.Tuple m K l, q.1 = (p.intervals, G, Wl) ∧ IsFlat w q := by
  refine ⟨⟨(p.intervals, G, Wl), fun j => IsFibreAut.isBundleStratum (p.2.1 j)
    (fun β => hB.aut j β) (fun β z => hP.strata j β z), fun j β z hz c hc => ?_,
    fun i j β => isWallMap_pullWall hB hw (hreg i j) hP (hsm i j β), fun i j β => ?_,
    fun i i' j β => ?_, p.2.isDatumShape⟩, rfl, ⟨fun i j β => isCollared_pullback hflat hB hw
        hle (hreg i j) hP,
      fun i i' j β => isNested_pullback hflat hB hw hle hreg hP i i' j β⟩⟩
  · obtain ⟨⟨z₀, hz₀, he⟩, -⟩ := (hP.strata j β z).1 hz
    rw [← he]
    exact p.2.2.1 j β z₀ hz₀ c hc
  · exact ⟨fun _ => w, continuousOn_const, fun _ _ => hw,
      isCollared_pullback hflat hB hw hle (hreg i j) hP⟩
  · exact ⟨fun _ => w, continuousOn_const, fun _ _ => hw,
      isNested_pullback hflat hB hw hle hreg hP i i' j β⟩

end CobordismSingularities.Extend
