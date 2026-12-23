/-
Colimits of sequences in the two parts of the library of spectra.
-/
import Canon.Bridge.Proofs.StableHomotopy.Spectrum
import Canon.Lemmas.StableHomotopy.ColimitCompact
import Canon.Lemmas.StableHomotopy.ColimitDesc
import Canon.Lemmas.StableHomotopy.EquivariantColimit
import Canon.Other.Proofs.Lemmas.StableHomotopy.ColimitHomotopy

/-!
# Colimits of compared sequences

Maps from the stages of a sequence of spectra to those of a sequence of the other part of the library give a
map of colimits.  It is a weak equivalence when the maps of the stages are and the maps of both
sequences are closed embeddings of T1 spaces.

## Main definition

* `SequentialSpectrum.colimitToOther`: the map of colimits.

## Main statement

* `SequentialSpectrum.weakEquivalences_colimitToOther`: it is a weak equivalence.
* `GSpectrum.borelWeakEquivalences_of_compared`: a map of colimits that is compared stage by stage
  with a stable equivalence of the other part of the library is a Borel weak equivalence.
-/

noncomputable section

open CategoryTheory Topology
open Canon.StableHomotopy.Spectrum (sequentialColimit colimitInclusion transition
  map_comp_colimitInclusion stableHomotopyMap stableHomotopyMap_comp
  exists_stableHomotopyMap_colimitInclusion stableHomotopyMap_colimitInclusion_eq_iff)

namespace SequentialSpectrum

variable {F : ℕ → SequentialSpectrum.{0}} {f : ∀ m, F m ⟶ F (m + 1)}
  {E : ℕ ⥤ Canon.StableHomotopy.Spectrum} (φ : ∀ m, F m ⟶ ofOther.obj (E.obj m))
  (hcomm : ∀ m, f m ≫ φ (m + 1) = φ m ≫ ofOther.map (E.map (homOfLE (Nat.le_succ m))))

/-- The map of colimits given by maps of the stages to a sequence of the other part of the library. -/
def colimitToOther : colimit F f ⟶ ofOther.obj (sequentialColimit E) :=
  colimitDesc F f (fun m => φ m ≫ ofOther.map (colimitInclusion E m)) fun m => by
    rw [← Category.assoc, hcomm, Category.assoc, ← Functor.map_comp, map_comp_colimitInclusion]

theorem colimitIncl_colimitToOther (m : ℕ) :
    colimitIncl F f m ≫ colimitToOther φ hcomm = φ m ≫ ofOther.map (colimitInclusion E m) :=
  rfl

include hcomm in
theorem toStage_comp_ofOther (i d : ℕ) :
    toStage F f i d ≫ φ (i + d) = φ i ≫ ofOther.map (E.map (homOfLE (Nat.le_add_right i d))) := by
  induction d with
  | zero =>
    refine (Category.id_comp (φ i)).trans ?_
    rw [show homOfLE (Nat.le_add_right i 0) = 𝟙 i from rfl, E.map_id, ofOther.map_id]
    exact (Category.comp_id (φ i)).symm
  | succ d ih =>
    show (toStage F f i d ≫ f (i + d)) ≫ φ (i + d + 1) = _
    rw [Category.assoc, hcomm, ← Category.assoc, ih, Category.assoc, ← Functor.map_comp,
      ← E.map_comp]
    rfl

/-- The comparison of homotopy groups along a map to a spectrum of the other part of the library. -/
theorem toAdd_homotopyGroupEquivOther_comp {X : SequentialSpectrum.{0}}
    {Y Z : Canon.StableHomotopy.Spectrum} (a : X ⟶ ofOther.obj Y) (b : Y ⟶ Z) (p : ℤ)
    (x : X.homotopyGroup p) :
    Multiplicative.toAdd ((ofOther.obj Z).homotopyGroupEquivOther p
        (Hom.homotopyGroupMap (a ≫ ofOther.map b) p x)) =
      stableHomotopyMap b p (Multiplicative.toAdd
        ((ofOther.obj Y).homotopyGroupEquivOther p (a.homotopyGroupMap p x))) :=
  (congrArg (fun z => Multiplicative.toAdd ((ofOther.obj Z).homotopyGroupEquivOther p z))
    (Hom.homotopyGroupMap_comp a (ofOther.map b) p x)).trans (homotopyGroupEquivOther_map p _ _)

/-- The map of colimits is a weak equivalence when the maps of the stages are. -/
theorem weakEquivalences_colimitToOther (hf : ∀ m n, IsClosedEmbedding (Hom.app (f m) n))
    (hT : ∀ m n, T1Space ((F m).space n))
    (hE : ∀ i q, IsClosedEmbedding (transition E (Nat.le_succ i) q))
    [∀ i q, T1Space ((E.obj i).space q)] (hφ : ∀ m, weakEquivalences (φ m)) :
    weakEquivalences (colimitToOther φ hcomm) := by
  intro p
  let e := fun Y : Canon.StableHomotopy.Spectrum =>
    ((ofOther.obj Y).homotopyGroupEquivOther p).toEquiv.trans Multiplicative.toAdd
  have hstage : ∀ m x, e _ ((colimitToOther φ hcomm).homotopyGroupMap p
      ((colimitIncl F f m).homotopyGroupMap p x)) =
      stableHomotopyMap (colimitInclusion E m) p (e _ ((φ m).homotopyGroupMap p x)) := fun m x =>
    (congrArg (e _) (Hom.homotopyGroupMap_comp _ _ _ _).symm).trans
      (toAdd_homotopyGroupEquivOther_comp (φ m) (colimitInclusion E m) p x)
  refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨d, x, rfl⟩ := exists_homotopyGroupMap_colimitIncl_eq F f hf hT 0 p z
    have h1 : stableHomotopyMap (colimitInclusion E (0 + d)) p
        (e _ ((φ (0 + d)).homotopyGroupMap p x)) =
        stableHomotopyMap (colimitInclusion E (0 + d)) p
          (e _ ((φ (0 + d)).homotopyGroupMap p 1)) := by
      refine (hstage _ x).symm.trans (Eq.trans (congrArg (e _) ?_) (hstage _ 1))
      rw [hz, map_one, map_one]
    obtain ⟨j, h, h', hj⟩ := (stableHomotopyMap_colimitInclusion_eq_iff hE _ _).1 h1
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have key : ∀ y, e _ ((φ (0 + d + c)).homotopyGroupMap p
        ((toStage F f (0 + d) c).homotopyGroupMap p y)) =
        stableHomotopyMap (E.map (homOfLE h)) p (e _ ((φ (0 + d)).homotopyGroupMap p y)) :=
      fun y => (congrArg (e _) ((Hom.homotopyGroupMap_comp _ _ _ _).symm.trans
        (congrArg (fun χ => Hom.homotopyGroupMap χ p y)
          (toStage_comp_ofOther φ hcomm (0 + d) c)))).trans
            (toAdd_homotopyGroupEquivOther_comp (φ (0 + d)) _ p y)
    have hx : (toStage F f (0 + d) c).homotopyGroupMap p x = 1 :=
      ((hφ _ p).1 ((e _).injective ((key x).trans (hj.trans (key 1).symm)))).trans (map_one _)
    refine Eq.trans ?_ (map_one ((colimitIncl F f (0 + d + c)).homotopyGroupMap p))
    rw [← hx, ← Hom.homotopyGroupMap_comp, toStage_comp_colimitIncl]
  · obtain ⟨i, a, ha⟩ := exists_stableHomotopyMap_colimitInclusion hE (e _ w)
    obtain ⟨x, hx⟩ := (hφ i p).2 ((e _).symm a)
    refine ⟨(colimitIncl F f i).homotopyGroupMap p x, (e _).injective ?_⟩
    rw [hstage, hx]
    exact (congrArg _ ((e _).apply_symm_apply a)).trans ha

end SequentialSpectrum

namespace GSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  {F F' : ℕ → GSpectrum.{0} G} {f : ∀ m, F m ⟶ F (m + 1)} {f' : ∀ m, F' m ⟶ F' (m + 1)}
  {E E' : ℕ ⥤ Canon.StableHomotopy.Spectrum}
  [∀ i q, T1Space ((E.obj i).space q)] [∀ i q, T1Space ((E'.obj i).space q)]

/-- A map of colimits that on the stages is compared, through weak equivalences, with a stable
equivalence of colimits of the other part of the library is a Borel weak equivalence. -/
theorem borelWeakEquivalences_of_compared (φ : colimit F f ⟶ colimit F' f')
    (u : ∀ k, F k ⟶ F' k) (hu : ∀ k, colimitIncl F f k ≫ φ = u k ≫ colimitIncl F' f' k)
    (c : ∀ k, (F k).toSequentialSpectrum ⟶ SequentialSpectrum.ofOther.obj (E.obj k))
    (hc : ∀ k, SequentialSpectrum.weakEquivalences (c k))
    (hcf : ∀ k, (f k).hom ≫ c (k + 1) =
      c k ≫ SequentialSpectrum.ofOther.map (E.map (homOfLE (Nat.le_succ k))))
    (c' : ∀ k, (F' k).toSequentialSpectrum ⟶ SequentialSpectrum.ofOther.obj (E'.obj k))
    (hc' : ∀ k, SequentialSpectrum.weakEquivalences (c' k))
    (hcf' : ∀ k, (f' k).hom ≫ c' (k + 1) =
      c' k ≫ SequentialSpectrum.ofOther.map (E'.map (homOfLE (Nat.le_succ k))))
    (α : ∀ k, E.obj k ⟶ E'.obj k) (hα : ∀ k, (u k).hom ≫ c' k =
      c k ≫ SequentialSpectrum.ofOther.map (α k))
    (g : sequentialColimit E ⟶ sequentialColimit E')
    (hg : ∀ k, colimitInclusion E k ≫ g = α k ≫ colimitInclusion E' k)
    (hgw : Canon.StableHomotopy.stableEquivalences g)
    (hf : ∀ m n, IsClosedEmbedding (SequentialSpectrum.Hom.app (f m).hom n))
    (hT : ∀ m n, T1Space ((F m).space n))
    (hf' : ∀ m n, IsClosedEmbedding (SequentialSpectrum.Hom.app (f' m).hom n))
    (hT' : ∀ m n, T1Space ((F' m).space n))
    (hE : ∀ i q, IsClosedEmbedding (transition E (Nat.le_succ i) q))
    (hE' : ∀ i q, IsClosedEmbedding (transition E' (Nat.le_succ i) q)) :
    borelWeakEquivalences G φ := by
  let a := SequentialSpectrum.colimitToOther (E := E) c hcf
  let b := SequentialSpectrum.colimitToOther (E := E') c' hcf'
  let φ' : SequentialSpectrum.colimit (fun m => (F m).toSequentialSpectrum) (fun m => (f m).hom) ⟶
      SequentialSpectrum.colimit (fun m => (F' m).toSequentialSpectrum) (fun m => (f' m).hom) :=
    Hom.hom φ
  have ha : SequentialSpectrum.weakEquivalences a :=
    SequentialSpectrum.weakEquivalences_colimitToOther c hcf hf hT hE hc
  have hb : SequentialSpectrum.weakEquivalences b :=
    SequentialSpectrum.weakEquivalences_colimitToOther c' hcf' hf' hT' hE' hc'
  have hgw' : SequentialSpectrum.weakEquivalences (SequentialSpectrum.ofOther.map g) :=
    (SequentialSpectrum.stableEquivalences_toOther_iff _).1 hgw
  have h : φ' ≫ b = a ≫ SequentialSpectrum.ofOther.map g := by
    refine SequentialSpectrum.colimit_hom_ext _ _ fun k => ?_
    have h1 : SequentialSpectrum.colimitIncl (fun m => (F m).toSequentialSpectrum)
        (fun m => (f m).hom) k ≫ φ' = (u k).hom ≫ SequentialSpectrum.colimitIncl
          (fun m => (F' m).toSequentialSpectrum) (fun m => (f' m).hom) k :=
      congrArg Hom.hom (hu k)
    rw [← Category.assoc, h1, Category.assoc, SequentialSpectrum.colimitIncl_colimitToOther,
      ← Category.assoc, hα k, Category.assoc, ← Functor.map_comp, ← hg k, Functor.map_comp,
      ← Category.assoc, ← SequentialSpectrum.colimitIncl_colimitToOther (f := fun m => (f m).hom)
        c hcf, Category.assoc]
  show SequentialSpectrum.weakEquivalences φ'
  exact SequentialSpectrum.weakEquivalences.of_postcomp φ' b hb
    (h ▸ SequentialSpectrum.weakEquivalences.comp_mem _ _ ha hgw')

end GSpectrum

end
