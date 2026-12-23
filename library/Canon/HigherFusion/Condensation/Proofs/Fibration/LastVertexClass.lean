import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne

/-!
# Right horns from last vertices

A class of maps of simplicial sets that contains the last vertices of the simplices, is closed
under isomorphisms, composition and cobase change, and cancels from the left among monomorphisms
contains every horn missing a facet other than the initial one. The union of some faces with a
common last vertex is built from that vertex one face at a time, and a horn is this union with
possibly one more facet glued along a smaller horn. If the class is also closed under the small
object argument it then contains all right anodyne maps.

## Main definitions

* `HigherFusion.Condensation.lastVertex a`: the last vertex of a standard simplex.
* `HigherFusion.Condensation.IsLastVertexClass W`: the closure properties used.

## Main results

* `HigherFusion.Condensation.IsLastVertexClass.horn`: the horns belong to the class.
* `HigherFusion.Condensation.IsLastVertexClass.of_rightAnodyne`: so do right anodyne maps.
-/

open CategoryTheory Simplicial Opposite Limits SSet.stdSimplex

universe u

namespace HigherFusion.Condensation

/-- The inclusion of the last vertex of a standard simplex. -/
def lastVertex (a : SimplexCategory) :
    (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) ⟶ SSet.stdSimplex.obj a :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ a (Fin.last a.len))

/-- A class of maps of simplicial sets containing the last vertices and closed under
isomorphisms, composition, cobase change and cancellation from the left among monomorphisms. -/
structure IsLastVertexClass (W : MorphismProperty SSet.{u}) : Prop where
  respectsIso : W.RespectsIso
  last_mem (a : SimplexCategory) : W (lastVertex a)
  comp_mem {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : W f → W g → W (f ≫ g)
  of_isPushout {P Q R S : SSet.{u}} {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S} {d : R ⟶ S} :
    IsPushout a b c d → W b → W c
  of_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] : W f → W (f ≫ g) → W g

namespace IsLastVertexClass

variable {W : MorphismProperty SSet.{u}} {N : ℕ}

/-- An inclusion of subcomplexes of a simplex in the class. -/
def Includes (W : MorphismProperty SSet.{u}) (A B : (Δ[N] : SSet.{u}).Subcomplex) : Prop :=
  ∃ h : A ≤ B, W (SSet.Subcomplex.homOfLE h)

variable (hW : IsLastVertexClass W) {A B C : (Δ[N] : SSet.{u}).Subcomplex}

include hW

/-- Inclusions in the class compose. -/
theorem includes_trans (h : Includes W A B) (h' : Includes W B C) : Includes W A C := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨h', hh'⟩ := h'
  exact ⟨h.trans h', SSet.Subcomplex.homOfLE_comp h h' ▸ hW.comp_mem _ _ hh hh'⟩

/-- Inclusions in the class cancel from the left. -/
theorem includes_of_trans (hBC : B ≤ C) (h : Includes W A B) (h' : Includes W A C) :
    Includes W B C := by
  obtain ⟨_, hh⟩ := h
  obtain ⟨_, hh'⟩ := h'
  exact ⟨hBC, hW.of_comp _ (SSet.Subcomplex.homOfLE hBC) hh
    (by rw [SSet.Subcomplex.homOfLE_comp]; exact hh')⟩

/-- Inclusions in the class are stable under unions. -/
theorem includes_sup (h : Includes W (A ⊓ C) C) : Includes W A (A ⊔ C) := by
  obtain ⟨_, hh⟩ := h
  have sq : SSet.Subcomplex.BicartSq (A ⊓ C) A C (A ⊔ C) := ⟨rfl, rfl⟩
  exact ⟨le_sup_left, hW.of_isPushout sq.isPushout hh⟩

/-- The largest vertex of a face includes in it. -/
theorem includes_face_max {S : Finset (Fin (N + 1))} {t : Fin (N + 1)} (ht : t ∈ S)
    (hmax : ∀ x ∈ S, x ≤ t) :
    Includes W (face {t}) (face S : (Δ[N] : SSet.{u}).Subcomplex) := by
  obtain ⟨l, hl⟩ : ∃ l, S.card = l + 1 := ⟨S.card - 1, by
    have := Finset.card_pos.2 ⟨t, ht⟩
    omega⟩
  let o := S.orderEmbOfFin hl
  let f : (⦋l⦌ : SimplexCategory) ⟶ ⦋N⦌ := SimplexCategory.Hom.mk o.toOrderHom
  have : Mono f := SimplexCategory.mono_iff_injective.2 o.injective
  have hS : Finset.univ.image o = S := S.image_orderEmbOfFin_univ hl
  have hlast : o (Fin.last l) = t := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hS.symm ▸ ht)
    exact le_antisymm (hmax _ (S.orderEmbOfFin_mem hl _)) (hi ▸ o.monotone (Fin.le_last i))
  let v : (⦋0⦌ : SimplexCategory) ⟶ ⦋l⦌ := SimplexCategory.const _ _ (Fin.last l)
  have : Mono v :=
    SimplexCategory.mono_iff_injective.2 fun x y _ => Subsingleton.elim (α := Fin 1) x y
  have := Canon.mono_stdSimplexMap.{u} v
  have : Mono (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map v)) :=
    mono_of_mono_fac (SSet.Subcomplex.toRange_ι (SSet.stdSimplex.{u}.map v))
  have : IsIso (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map v)) := isIso_of_mono_of_epi _
  have := hW.respectsIso
  let e₀ : Arrow.mk (lastVertex.{u} ⦋l⦌) ≅
      Arrow.mk (SSet.Subcomplex.range (SSet.stdSimplex.{u}.map v)).ι :=
    Arrow.isoMk (asIso (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map v))) (Iso.refl _)
      ((SSet.Subcomplex.toRange_ι _).trans (Category.comp_id _).symm)
  have hface : W (SSet.Subcomplex.range (SSet.stdSimplex.{u}.map v)).ι :=
    (W.arrow_mk_iso_iff e₀).1 (hW.last_mem ⦋l⦌)
  obtain ⟨hle, ⟨e⟩⟩ := Canon.SimplicialSpace.nonempty_arrowIso_image f
    (SSet.Subcomplex.range (SSet.stdSimplex.{u}.map v))
  have hh := (W.arrow_mk_iso_iff e).1 hface
  have key : ∀ (A B : (Δ[N] : SSet.{u}).Subcomplex) (h : A ≤ B),
      A = SSet.Subcomplex.image (SSet.Subcomplex.range (SSet.stdSimplex.{u}.map v))
        (SSet.stdSimplex.map f) →
      B = SSet.Subcomplex.range (SSet.stdSimplex.{u}.map f) → Includes W A B :=
    fun A B h hA hB => by subst hA hB; exact ⟨h, hh⟩
  refine key _ _ ((face_le_face_iff _ _).2 (Finset.singleton_subset_iff.2 ht)) ?_ ?_
  · rw [Canon.SimplicialSpace.range_stdSimplexMap, Canon.SimplicialSpace.image_face]
    refine congrArg face ?_
    ext x
    simp [v, f, hlast, eq_comm]
  · rw [Canon.SimplicialSpace.range_stdSimplexMap]
    exact congrArg face hS.symm

/-- A common largest vertex includes in the union of the faces having it. -/
theorem includes_sup_faces {t : Fin (N + 1)} : ∀ (c : ℕ) (F : Finset (Finset (Fin (N + 1)))),
    F.card ≤ c → F.Nonempty → (∀ S ∈ F, t ∈ S ∧ ∀ x ∈ S, x ≤ t) →
      Includes W (face {t}) (F.sup face : (Δ[N] : SSet.{u}).Subcomplex)
  | 0, F, hc, hne, _ => absurd (Finset.card_pos.2 hne) (by omega)
  | c + 1, F, hc, hne, hF => by
    obtain ⟨S, hS⟩ := hne
    obtain ⟨hS₁, hS₂⟩ := hF S hS
    by_cases hne' : (F.erase S).Nonempty
    · have hcard : (F.erase S).card ≤ c := by
        rw [Finset.card_erase_of_mem hS]
        omega
      have h₁ := includes_sup_faces c (F.erase S) hcard hne' fun T hT =>
        hF T (Finset.mem_of_mem_erase hT)
      have h₂ := includes_sup_faces c ((F.erase S).image (· ∩ S))
        (Finset.card_image_le.trans hcard) (hne'.image _) fun T hT => by
          obtain ⟨T, hT', rfl⟩ := Finset.mem_image.1 hT
          exact ⟨Finset.mem_inter.2 ⟨(hF T (Finset.mem_of_mem_erase hT')).1, hS₁⟩,
            fun x hx => hS₂ x (Finset.mem_inter.1 hx).2⟩
      have e : (F.erase S).sup face ⊓ face S =
          (((F.erase S).image (· ∩ S)).sup face : (Δ[N] : SSet.{u}).Subcomplex) := by
        rw [Finset.apply_sup_eq_sup_comp (· ⊓ (face S : (Δ[N] : SSet.{u}).Subcomplex))
          (fun _ _ => Canon.SimplicialSpace.subcomplex_sup_inf _ _ _) (bot_inf_eq _),
          Finset.sup_image]
        exact Finset.sup_congr rfl fun T _ => face_inter_face _ _
      rw [← e] at h₂
      have h₃ := hW.includes_sup
        (hW.includes_of_trans inf_le_right h₂ (hW.includes_face_max hS₁ hS₂))
      have h := hW.includes_trans h₁ h₃
      rwa [sup_comm, ← Finset.sup_insert, Finset.insert_erase hS] at h
    · rw [Finset.not_nonempty_iff_eq_empty] at hne'
      rw [← Finset.insert_erase hS, hne', Finset.insert_empty, Finset.sup_singleton]
      exact hW.includes_face_max hS₁ hS₂

/-- The union of the facets of a face through one of its vertices other than the least includes
in the face. -/
theorem includes_horn : ∀ (c : ℕ) (S : Finset (Fin (N + 1))) {i s : Fin (N + 1)},
    S.card ≤ c → i ∈ S → s ∈ S → s < i →
      Includes W ((S.erase i).sup fun j => face (S.erase j))
        (face S : (Δ[N] : SSet.{u}).Subcomplex)
  | 0, S, i, _, hc, hi, _, _ => absurd (Finset.card_pos.2 ⟨i, hi⟩) (by omega)
  | c + 1, S, i, s, hc, hi, hs, hsi => by
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image S id ⟨i, hi⟩
    have hle : ((S.erase i).sup fun j => face (S.erase j)) ≤
        (face S : (Δ[N] : SSet.{u}).Subcomplex) :=
      Finset.sup_le fun j _ => (face_le_face_iff _ _).2 (Finset.erase_subset _ _)
    have hst : s ≠ t := (hsi.trans_le (hmax i hi)).ne
    -- the union of the facets through the largest vertex
    have h₁ : Includes W (face {t})
        (((S.erase i).erase t).sup fun j => face (S.erase j) :
          (Δ[N] : SSet.{u}).Subcomplex) := by
      have h := hW.includes_sup_faces (t := t) _ (((S.erase i).erase t).image (S.erase ·)) le_rfl
        ⟨S.erase s, Finset.mem_image.2 ⟨s, by simp [hst, hsi.ne, hs], rfl⟩⟩ fun T hT => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hT
          exact ⟨Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hj).1.symm, ht⟩,
            fun x hx => hmax x (Finset.mem_of_mem_erase hx)⟩
      rwa [Finset.sup_image] at h
    rcases eq_or_ne i t with rfl | hit
    · rw [Finset.erase_eq_of_notMem (Finset.notMem_erase _ _)] at h₁
      exact hW.includes_of_trans hle h₁ (hW.includes_face_max ht hmax)
    · have hti : t ∈ S.erase i := Finset.mem_erase.2 ⟨hit.symm, ht⟩
      -- the smaller horn in the facet opposite the largest vertex
      have h₂ := includes_horn c (S.erase t) (i := i) (s := s)
        (by rw [Finset.card_erase_of_mem ht]; omega)
        (Finset.mem_erase.2 ⟨hit, hi⟩) (Finset.mem_erase.2 ⟨hst, hs⟩) hsi
      have e : (((S.erase i).erase t).sup fun j => face (S.erase j)) ⊓ face (S.erase t) =
          (((S.erase t).erase i).sup fun j => face ((S.erase t).erase j) :
            (Δ[N] : SSet.{u}).Subcomplex) := by
        rw [Finset.apply_sup_eq_sup_comp (· ⊓ (face (S.erase t) : (Δ[N] : SSet.{u}).Subcomplex))
          (fun _ _ => Canon.SimplicialSpace.subcomplex_sup_inf _ _ _) (bot_inf_eq _),
          Finset.erase_right_comm]
        refine Finset.sup_congr rfl fun j _ => (face_inter_face _ _).trans (congrArg face ?_)
        ext x
        simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_erase]
        tauto
      rw [← e] at h₂
      have h₃ := hW.includes_trans h₁ (hW.includes_sup h₂)
      rw [sup_comm, ← Finset.sup_insert (f := fun j =>
        (face (S.erase j) : (Δ[N] : SSet.{u}).Subcomplex)), Finset.insert_erase hti] at h₃
      exact hW.includes_of_trans hle h₃ (hW.includes_face_max ht hmax)

/-- The class contains the horns missing a facet other than the initial one. -/
theorem horn {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ 0) : W Λ[n + 1, i].ι := by
  obtain ⟨h, hh⟩ := hW.includes_horn (N := n + 1) _ Finset.univ (i := i) (s := 0) le_rfl
    (Finset.mem_univ _) (Finset.mem_univ _) (Fin.pos_iff_ne_zero.2 hi)
  have := hW.respectsIso
  have e : ((Finset.univ.erase i).sup fun j =>
      (face (Finset.univ.erase j) : (Δ[n + 1] : SSet.{u}).Subcomplex)) = Λ[n + 1, i] := by
    rw [SSet.horn_eq_iSup]
    refine le_antisymm (Finset.sup_le fun j hj => ?_) (iSup_le fun j => ?_)
    · refine le_iSup_of_le ⟨j, fun h => (Finset.mem_erase.1 hj).1 (Set.mem_singleton_iff.1 h)⟩
        (le_of_eq ?_)
      rw [Finset.compl_singleton]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup
        (Finset.mem_erase.2 ⟨fun h => j.2 (Set.mem_singleton_iff.2 h), Finset.mem_univ j.1⟩))
      rw [Finset.compl_singleton]
  have key : ∀ (A B : (Δ[n + 1] : SSet.{u}).Subcomplex) (h : A ≤ B),
      W (SSet.Subcomplex.homOfLE h) → B = ⊤ → W A.ι := fun A B h hh hB => by
    subst hB
    let e₁ : Arrow.mk (SSet.Subcomplex.homOfLE h) ≅ Arrow.mk A.ι :=
      Arrow.isoMk (Iso.refl _) (SSet.Subcomplex.topIso (Δ[n + 1] : SSet.{u}))
        ((Category.id_comp _).trans (SSet.Subcomplex.homOfLE_ι h).symm)
    exact (W.arrow_mk_iso_iff e₁).1 hh
  exact e ▸ key _ _ h hh (face_univ _)

/-- A saturated such class contains all right anodyne maps. -/
theorem of_rightAnodyne (hsat : ∀ {K L : SSet.{u}} (c : K ⟶ L) (I : MorphismProperty SSet.{u}),
      (∀ ⦃X Y : SSet.{u}⦄ (g : X ⟶ Y), I g → W g) → I.rlp.llp c → W c)
    {K L : SSet.{u}} {c : K ⟶ L} (hc : SSet.rightAnodyne c) : W c :=
  hsat c (fun _ _ g => ∃ (n : ℕ) (i : Fin (n + 2)), i ≠ 0 ∧
      Nonempty (Arrow.mk Λ[n + 1, i].ι ≅ Arrow.mk g))
    (fun _ _ _ ⟨_, _, hi, ⟨e⟩⟩ =>
      have := hW.respectsIso
      (W.arrow_mk_iso_iff e).1 (hW.horn hi))
    fun _ _ q hq => hc q fun n i hi =>
      hq _ ⟨n, i, (Fin.pos_iff_ne_zero.1 hi), ⟨Iso.refl _⟩⟩

end IsLastVertexClass

end HigherFusion.Condensation
