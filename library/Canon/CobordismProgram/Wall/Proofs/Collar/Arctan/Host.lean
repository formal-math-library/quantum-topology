import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismProgram.Wall.Proofs.Collar.Arctan.Inverse
import Canon.CobordismProgram.Wall.Proofs.Collar.Arctan.LevelModels
import Canon.CobordismProgram.Wall.Proofs.Collar.Arctan.Symmetries

/-!
# The collared world as a host

The bordisms in the band whose pullbacks along the arctangent have a standard collar and data in
the filtration contain the level models and are kept by regridding, reversals and reflections;
pulling back identifies them with the collared bordisms with data in the filtration.  The collared
bordisms without critical points on the wall may have any critical points off it, so as the first
class of a host one takes those without critical points anywhere; with the classes of the higher
indices they are a host, and what is proved in a host is pulled back to the collared bordisms.

## Main definitions

* `CobordismProgram.Collar.bandFiltration n K`: the classes.
* `CobordismProgram.Collar.toCollar n K`: the pullback to the collared bordisms.
* `CobordismProgram.Collar.hostFiltration n K`: the classes, regular at the first index.
* `CobordismProgram.Collar.hostToCollar n K`: their pullback to the collared bordisms.
* `CobordismProgram.Collar.collarHost`: the host.

## Main results

* `CobordismProgram.Collar.isIso_toCollar`, `isIso_hostToCollar_succ`: the identifications.
* `CobordismProgram.Collar.hostToCollar_naturality`.
* `CobordismProgram.Collar.isIso_hostRegular`: the first class.
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism HigherCat
open CobordismGeneral (labelType)
open CobordismLow (Opens.fieldBord Local.Sub)
open CobordismGeneral.Values (timeReversal frameReflection spaceSign)
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismProgram.Collar

variable (n K : ℕ)

/-- The bordisms in the band whose pullbacks are collared with data in the filtration. -/
def bandFiltration : Local.Sub (Opens.fieldBord (labelType (n + 1))) :=
  Local.Sub.range ((Local.Sub.preimage (arctanMap (labelType (n + 1))) (collarFiltration n K)).ι ≫
    (bandSub (labelType (n + 1))).ι)

variable {n K}

/-- Membership in the classes. -/
theorem mem_bandFiltration_iff {d : CobordismLow.Local.Index (n + 1)} {l : SimplexCategoryᵒᵖ}
    {z : ((Opens.fieldBord (labelType (n + 1))).obj d).obj l} :
    (bandFiltration n K).Mem z ↔
      ∃ h : IsInBand (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family,
        (collarFiltration n K).Mem (arctanStructured
          (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) h :
            ((Opens.fieldBord (labelType (n + 1))).obj d).obj l) := by
  constructor
  · rintro ⟨⟨⟨w, hw⟩, hC⟩, rfl⟩
    exact ⟨hw, hC⟩
  · rintro ⟨h, hC⟩
    exact ⟨⟨⟨z, h⟩, hC⟩, rfl⟩

variable (n K)

/-- The pullback of the classes to all labelled bordisms. -/
def toArctan : (bandFiltration n K).toDiagram ⟶ Opens.fieldBord (labelType (n + 1)) :=
  Local.Sub.lift (bandFiltration n K).ι (bandSub (labelType (n + 1)))
    (fun z ↦ (mem_bandFiltration_iff.1 z.2).1) ≫ arctanMap (labelType (n + 1))

/-- The pullback to the collared bordisms. -/
def toCollar : (bandFiltration n K).toDiagram ⟶ (collarFiltration n K).toDiagram :=
  Local.Sub.lift (toArctan n K) (collarFiltration n K) fun z ↦ (mem_bandFiltration_iff.1 z.2).2

/-- **The pullback identifies the classes with the collared bordisms.** -/
theorem isIso_toCollar : IsIso (toCollar n K) :=
  Local.Sub.isIso_lift (toArctan n K) _ (fun z ↦ (mem_bandFiltration_iff.1 z.2).2)
    (fun {_ _} _ _ e ↦ Subtype.ext (arctanStructured_injective e :))
    fun z hz ↦ by
      obtain ⟨τ, h, hτ⟩ := exists_arctanStructured_eq
        (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _)
      exact ⟨⟨τ, mem_bandFiltration_iff.2 ⟨h, hτ.symm ▸ hz⟩⟩, hτ⟩

/-- The classes increase. -/
theorem monotone_bandFiltration : Monotone (bandFiltration n) := fun _ _ hK _ _ z hz ↦ by
  obtain ⟨h, hC⟩ := mem_bandFiltration_iff.1 hz
  exact mem_bandFiltration_iff.2 ⟨h, monotone_collarFiltration hK _ hC⟩

variable {n K}

/-- The pullbacks commute with the inclusions. -/
theorem toCollar_naturality {K' : ℕ} (h : K ≤ K') :
    Local.Sub.homOfLE (monotone_bandFiltration n h) ≫ toCollar n K' =
      toCollar n K ≫ Local.Sub.homOfLE (monotone_collarFiltration h) := by
  ext d l ⟨z, hz⟩
  exact Subtype.ext (Eq.trans (b := arctanStructured
    (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _)
    (mem_bandFiltration_iff.1 hz).1) rfl rfl)

/-- A pullback has no critical points of the last time exactly when the bordism has none. -/
theorem mem_filtration_zero_arctanStructured {n : ℕ} {d : CobordismLow.Local.Index (n + 1)}
    {l : SimplexCategoryᵒᵖ} (z : ((Opens.fieldBord (labelType (n + 1))).obj d).obj l)
    (h : IsInBand (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family) :
    (CobordismGeneral.Generation.filtration n 0).Mem
        (arctanStructured (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) h :
          ((Opens.fieldBord (labelType (n + 1))).obj d).obj l) ↔
      (CobordismGeneral.Generation.filtration n 0).Mem z := by
  let σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _ := z
  refine ⟨fun hz q c hc hcrit ↦ ?_, fun hz p ↦ isCriticalIn_arctanStructured hz p⟩
  obtain ⟨R, hR, hband⟩ := h
  have e := arctanPoint_tanPoint (p := q.1) ((hband q.1 q.2).trans_lt hR)
  let p := tanPoint q.1
  let p' : (arctanStructured σ ⟨R, hR, hband⟩).family.total :=
    ⟨p, (Set.ext_iff.1 (total_arctanFamily σ.family ⟨R, hR, hband⟩) p).2
      (show arctanPoint n p ∈ σ.family.total from e ▸ q.2)⟩
  obtain ⟨c', hc'⟩ := CobordismGeneral.exists_isFrameChart (arctanStructured σ ⟨R, hR, hband⟩) p'
  have h0 := (CobordismGeneral.fderiv_time_eq_zero_iff hc _).1 hcrit
  refine absurd (hz p' c' hc' ((CobordismGeneral.fderiv_time_eq_zero_iff hc' _).2 fun i ↦ ?_))
    (CobordismGeneral.CriticalData.not_isInFiltration_zero _)
  have hv : ∀ q' : σ.family.total, q'.1 = q.1 → (value σ q').1 i = (value σ q).1 i :=
    fun q' hq ↦ by rw [Subtype.ext hq]
  refine Eq.trans ?_ (h0 i)
  rw [← hv ⟨arctanPoint n p,
    (Set.ext_iff.1 (total_arctanFamily σ.family ⟨R, hR, hband⟩) p).1 p'.2⟩ e]
  rfl

variable (n K)

/-- The classes of the host: at the first index the bordisms without critical points anywhere. -/
def hostFiltration : Local.Sub (Opens.fieldBord (labelType (n + 1))) :=
  Nat.casesOn K (Local.Sub.inter (bandFiltration n 0) (CobordismGeneral.Generation.filtration n 0))
    fun K ↦ bandFiltration n (K + 1)

/-- The classes of the host are among those in the band. -/
theorem hostFiltration_le : hostFiltration n K ≤ bandFiltration n K := by
  rcases K with - | K
  exacts [Local.Sub.inter_le_left _ _, le_rfl]

/-- The classes of the host increase. -/
theorem monotone_hostFiltration : Monotone (hostFiltration n) := fun K K' hK ↦ by
  rcases K' with - | K'
  · rw [Nat.le_zero.1 hK]
  · exact (hostFiltration_le n K).trans (monotone_bandFiltration n hK)

/-- The pullback of the classes of the host to the collared bordisms. -/
def hostToCollar : (hostFiltration n K).toDiagram ⟶ (collarFiltration n K).toDiagram :=
  Local.Sub.homOfLE (hostFiltration_le n K) ≫ toCollar n K

/-- **Above the first index the pullback identifies the classes with the collared bordisms.** -/
theorem isIso_hostToCollar_succ : IsIso (hostToCollar n (K + 1)) :=
  isIso_toCollar n (K + 1)

variable {n K}

/-- The pullbacks of the classes of the host commute with the inclusions. -/
theorem hostToCollar_naturality {K' : ℕ} (h : K ≤ K') :
    Local.Sub.homOfLE (monotone_hostFiltration n h) ≫ hostToCollar n K' =
      hostToCollar n K ≫ Local.Sub.homOfLE (monotone_collarFiltration h) := by
  ext d l z
  exact Subtype.ext (Eq.trans (b := arctanStructured
    (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _)
    (mem_bandFiltration_iff.1 (hostFiltration_le n K _ z.2)).1) rfl rfl)

variable (n)

/-- The pullback of a member of the first class is collared without critical points. -/
theorem mem_hostRegular {d : CobordismLow.Local.Index (n + 1)} {l : SimplexCategoryᵒᵖ}
    (z : ((hostFiltration n 0).toDiagram.obj d).obj l) :
    (Local.Sub.inter (collarFiltration n 0) (CobordismGeneral.Generation.filtration n 0)).Mem
      (((hostToCollar n 0 ≫ (collarFiltration n 0).ι).app d).app l z) :=
  And.intro (mem_bandFiltration_iff.1 z.2.1).2
    ((mem_filtration_zero_arctanStructured z.1 (mem_bandFiltration_iff.1 z.2.1).1).2 z.2.2)

/-- The pullback of the first class to the collared bordisms without critical points. -/
def hostRegular : (hostFiltration n 0).toDiagram ⟶
    (Local.Sub.inter (collarFiltration n 0)
      (CobordismGeneral.Generation.filtration n 0)).toDiagram :=
  Local.Sub.lift (hostToCollar n 0 ≫ (collarFiltration n 0).ι)
    (Local.Sub.inter (collarFiltration n 0) (CobordismGeneral.Generation.filtration n 0))
    (mem_hostRegular n)

/-- **The pullback identifies the first class with the collared bordisms without critical
points.** -/
theorem isIso_hostRegular : IsIso (hostRegular n) :=
  Local.Sub.isIso_lift (hostToCollar n 0 ≫ (collarFiltration n 0).ι) _ (mem_hostRegular n)
    (fun {_ _} _ _ e ↦ Subtype.ext (arctanStructured_injective e :))
    fun z hz ↦ by
      obtain ⟨τ, h, hτ⟩ := exists_arctanStructured_eq
        (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _)
      exact ⟨⟨τ, mem_bandFiltration_iff.2 ⟨h, hτ.symm ▸ hz.1⟩,
        (mem_filtration_zero_arctanStructured τ h).1 (hτ.symm ▸ hz.2)⟩, hτ⟩

variable {n}

/-- **The collared bordisms as a host.** -/
@[implicit_reducible]
def collarHost : Host where
  sub := hostFiltration
  mono := monotone_hostFiltration
  regrid {n K d l l' σ c J} hJ hσ := by
    suffices hb : (bandFiltration n K).Mem σ → (bandFiltration n K).Mem
        (CobordismLow.Sites.regrid hJ : ((Opens.fieldBord (labelType (n + 1))).obj d).obj l') by
      rcases K with - | K
      · exact ⟨hb hσ.1, hσ.2.piece (CobordismLow.Sites.isPiece_regrid hJ)⟩
      · exact hb hσ
    intro hσ
    obtain ⟨h, hQ, hC⟩ := mem_bandFiltration_iff.1 hσ
    have hp := CobordismLow.Sites.isPiece_regrid hJ
    refine mem_bandFiltration_iff.2 ⟨h.piece hp, ?_, hC.piece (isPiece_arctanStructured h _ hp)⟩
    exact (Relative.isPointProperty_atWall (CobordismGeneral.isPointProperty_isCriticalIn
      (CobordismGeneral.Generation.isOpenCondition_isInFiltration K))).forall_piece
        (isPiece_arctanStructured h (h.piece hp) hp) hQ
  profile_along {n k c K P _ _ d l D B μ o} h {tag} g hB _ hQ := by
    have hb := mem_bandFiltration_iff.2 ⟨isInBand_family g h,
      fun p _ ↦ isCriticalIn_arctanStructured hQ p,
      hasCollar_arctanStructured_family g h hB⟩
    rcases K with - | K
    exacts [⟨hb, hQ⟩, hb]
  reversal {n K i} hi {d l} z hz := by
    suffices hb : (bandFiltration n K).Mem z →
        (bandFiltration n K).Mem (((timeReversal i).app d).app l z) by
      rcases K with - | K
      · exact ⟨hb hz.1, CobordismGeneral.Generation.hasCriticalPointsIn_timeReversal hi
          (CobordismGeneral.CriticalData.isSlopeFree_isInFiltration 0) z hz.2⟩
      · exact hb hz
    intro hz
    obtain ⟨h, hC⟩ := mem_bandFiltration_iff.1 hz
    have h' : IsInBand (((timeReversal i).app d).app l z :
        StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family :=
      h.imp fun _ hR ↦ ⟨hR.1, fun p hp ↦ hR.2 (CobordismGeneral.Values.reversePoint i p)
        ((CobordismGeneral.Values.mem_total_reverseFamily i).1 hp)⟩
    refine mem_bandFiltration_iff.2 ⟨h', ?_⟩
    rw [arctanStructured_timeReversal i h h']
    exact mem_collarFiltration_timeReversal hi hC
  reflection {n K} j {r} hj hr {d l} z hz := by
    suffices hb : (bandFiltration n K).Mem z →
        (bandFiltration n K).Mem (((frameReflection j r).app d).app l z) by
      rcases K with - | K
      · exact ⟨hb hz.1, CobordismGeneral.Values.hasCriticalPointsIn_frameReflection
          (CobordismGeneral.Values.isReflectionStable_isInFiltration 0) j r z hz.2⟩
      · exact hb hz
    intro hz
    obtain ⟨h, hC⟩ := mem_bandFiltration_iff.1 hz
    have h' : IsInBand (((frameReflection j r).app d).app l z :
        StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family :=
      h.imp fun _ hR ↦ ⟨hR.1, fun p hp ↦ by
        have e := hR.2 _ ((CobordismGeneral.Values.mem_total_reflectFamily j).1 hp)
        rwa [CobordismGeneral.Values.reflectPoint, CobordismGeneral.Values.reflectSpace_fst,
          show spaceSign j (n + 1) = 1 from if_neg hj.symm, one_mul] at e⟩
    refine mem_bandFiltration_iff.2 ⟨h', ?_⟩
    rw [arctanStructured_frameReflection hj r h h']
    refine mem_collarFiltration_frameReflection (fun e ↦ hj ?_) hr hC
    simpa using congrArg (Equiv.swap 0 (n + 1)) e

end CobordismProgram.Collar
