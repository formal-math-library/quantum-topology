/-
The absorption of a prism glued to the boundary of a complex.
-/
import Canon.DefectTQFT.Proofs.PL.Main
import Canon.Lemmas.DefectTQFT.PL.LinkChains
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.PrismTriangulation

/-!
# Absorbing a prism at the boundary

A complex whose boundary is a full subcomplex is enlarged by the staircase prism over the
boundary, glued along the top. With the outer end named like the old boundary the enlarged
complex is joined to the old one relative to the boundary, when the old one has half-space fans
at the boundary vertices.

* `DefectTQFT.exists_folds_collar`: the enlarged complex folds onto the old one.
* `DefectTQFT.mem_iff_of_collar`: the outer end is full.
* `DefectTQFT.image_support_eq_of_collar`: a homeomorphism of collared complexes keeps the names
  over the boundary if it is the identity of the outer end.
* `DefectTQFT.isConeable_link_of_fan`: coneable links at the boundary.
-/

open Finset Pachner
open Canon.Stellar (baseFaces empty_mem_baseFaces)
open TriangulationB (prismProj prismProj_castAdd prismProj_natAdd castAdd_ne_natAdd)

namespace DefectTQFT

variable {n N M : ℕ} {S : AbstractSimplicialComplex (Fin n)} {T : AbstractSimplicialComplex (Fin N)}
  {U : AbstractSimplicialComplex (Fin M)} {ι : Fin n → Fin N} {g₀ : Fin (n + n) → Fin M}
  {g₁ : Fin N → Fin M}

/-- A simplex of the staircase prism: it lies over a simplex and no bottom vertex comes after a
top one. -/
def IsPrismFace (S : AbstractSimplicialComplex (Fin n)) (t : Finset (Fin (n + n))) : Prop :=
  t.image (prismProj n) ∈ S.faces ∧
    ∀ a b, Fin.natAdd n a ∈ t → Fin.castAdd n b ∈ t → b ≤ a

/-- `U` is the union of the prism over the boundary `S`, placed by `g₀`, and of `T`, placed by
`g₁`, glued along the top of the prism and the boundary `ι` of `T`, in which it is full. -/
structure IsCollared (S : AbstractSimplicialComplex (Fin n)) (T : AbstractSimplicialComplex (Fin N))
    (U : AbstractSimplicialComplex (Fin M)) (ι : Fin n → Fin N) (g₀ : Fin (n + n) → Fin M)
    (g₁ : Fin N → Fin M) : Prop where
  injective : Function.Injective ι
  injective₀ : Function.Injective g₀
  injective₁ : Function.Injective g₁
  comm : ∀ u, g₀ (Fin.natAdd n u) = g₁ (ι u)
  cover : ∀ v, v ∈ Set.range g₀ ∨ v ∈ Set.range g₁
  inter : ∀ a b, g₀ a = g₁ b → ∃ u, Fin.natAdd n u = a ∧ ι u = b
  mem_iff : ∀ s, s ∈ U.faces ↔
    (∃ t, IsPrismFace S t ∧ t.image g₀ = s) ∨ ∃ t ∈ T.faces, t.image g₁ = s
  full : ∀ s, s.image ι ∈ T.faces ↔ s ∈ S.faces

variable (h : IsCollared S T U ι g₀ g₁)
include h

/-- The bottom is off the old complex. -/
theorem IsCollared.castAdd_ne (u : Fin n) (b : Fin N) : g₀ (Fin.castAdd n u) ≠ g₁ b := fun e => by
  obtain ⟨v, hv, -⟩ := h.inter _ _ e
  exact castAdd_ne_natAdd u v hv.symm

/-- The outer end is a full subcomplex. -/
theorem mem_iff_of_collar (s : Finset (Fin n)) :
    s.image (g₀ ∘ Fin.castAdd n) ∈ U.faces ↔ s ∈ S.faces := by
  have e : (s.image (Fin.castAdd n)).image (prismProj n) = s := by
    rw [image_image, show prismProj n ∘ Fin.castAdd n = id from funext (prismProj_castAdd n),
      image_id]
  constructor
  · intro hs
    have hne : s.Nonempty := image_nonempty.1 (U.isRelLowerSet_faces hs).1
    rcases (h.mem_iff _).1 hs with ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
    · rw [← image_image] at hts
      rw [← e, ← image_injective h.injective₀ hts]
      exact ht.1
    · obtain ⟨u, hu⟩ := hne
      obtain ⟨b, -, hb⟩ := mem_image.1 (hts.symm ▸ mem_image_of_mem (g₀ ∘ Fin.castAdd n) hu)
      exact absurd hb.symm (h.castAdd_ne u b)
  · intro hs
    rw [← image_image]
    refine (h.mem_iff _).2 (Or.inl ⟨_, ⟨by rwa [e], fun a b ha _ => ?_⟩, rfl⟩)
    obtain ⟨c, -, hc⟩ := mem_image.1 ha
    exact absurd hc (castAdd_ne_natAdd c a)

variable {V E : Type*} [DecidableEq V] [Infinite V] [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E]

/-- The collared complex, with its outer end named like the old boundary, folds onto the old
complex relative to the boundary, each old vertex going to its name. -/
theorem exists_folds_collar (φ : Fin N ↪ V)
    (hfan : ∀ u, HasBoundaryFan E (univ.image (φ ∘ ι)) T φ (ι u)) :
    ∃ (θ : Fin M ↪ V) (f : V → V), (∀ u, θ (g₀ (Fin.castAdd n u)) = φ (ι u)) ∧
      (∀ v, θ v ∈ univ.image (φ ∘ ι) ↔ ∃ u, g₀ (Fin.castAdd n u) = v) ∧
      (∀ b, f (θ (g₁ b)) = φ b) ∧
      Folds (univ.image (φ ∘ ι)) (rename θ (baseFaces U)) f ∧
      rename f (rename θ (baseFaces U)) = rename φ (baseFaces T) := by
  classical
  set P := univ.image (φ ∘ ι)
  have hPι : ∀ u, φ (ι u) ∈ P := fun u => mem_image.2 ⟨u, mem_univ u, rfl⟩
  let k := P.finite_toSet.infinite_compl.natEmbedding
  let f : V → V := fun v => if hv : ∃ b, φ b = v then (k hv.choose.val : V) else v
  have hfφ : ∀ b, f (φ b) = k b.val := fun b => by
    have hv : ∃ b', φ b' = φ b := ⟨b, rfl⟩
    simp only [f, dif_pos hv]
    rw [φ.injective hv.choose_spec]
  obtain ⟨τ, hτ⟩ := exists_perm_eqOn (S := univ.image φ) (f := f) fun x hx y hy e => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    obtain ⟨b, -, rfl⟩ := mem_image.1 hy
    rw [hfφ, hfφ] at e
    rw [Fin.val_injective (k.injective (Subtype.ext e))]
  have hτP : ∀ b, τ (φ b) ∉ P := fun b hb => (k b.val).2 <| by
    rwa [hτ _ (mem_image_of_mem φ (mem_univ b)), hfφ] at hb
  -- the names of the enlarged complex
  let θ₀ : Fin M → V := fun v =>
    if hv : ∃ u, g₀ (Fin.castAdd n u) = v then φ (ι hv.choose)
    else if hv' : ∃ b, g₁ b = v then τ (φ hv'.choose) else Classical.arbitrary V
  have hθbot : ∀ u, θ₀ (g₀ (Fin.castAdd n u)) = φ (ι u) := fun u => by
    have hv : ∃ u', g₀ (Fin.castAdd n u') = g₀ (Fin.castAdd n u) := ⟨u, rfl⟩
    simp only [θ₀, dif_pos hv]
    rw [Fin.castAdd_injective n n (h.injective₀ hv.choose_spec)]
  have hθold : ∀ b, θ₀ (g₁ b) = τ (φ b) := fun b => by
    have hv : ¬∃ u, g₀ (Fin.castAdd n u) = g₁ b := fun ⟨u, hu⟩ => h.castAdd_ne u b hu
    have hv' : ∃ b', g₁ b' = g₁ b := ⟨b, rfl⟩
    simp only [θ₀, dif_neg hv, dif_pos hv']
    rw [h.injective₁ hv'.choose_spec]
  have hcases : ∀ v, (∃ u, v = g₀ (Fin.castAdd n u)) ∨ ∃ b, v = g₁ b := fun v => by
    rcases h.cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · induction a using Fin.addCases with
      | left u => exact Or.inl ⟨u, rfl⟩
      | right u => exact Or.inr ⟨ι u, h.comm u⟩
    · exact Or.inr ⟨b, rfl⟩
  have hinj : Function.Injective θ₀ := fun v w e => by
    rcases hcases v with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcases w with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [hθbot, hθbot] at e
      rw [h.injective (φ.injective e)]
    · rw [hθbot, hθold] at e
      exact absurd (e ▸ hPι a) (hτP b)
    · rw [hθbot, hθold] at e
      exact absurd (e ▸ hPι b) (hτP a)
    · rw [hθold, hθold] at e
      rw [φ.injective (τ.injective e)]
  set θ : Fin M ↪ V := ⟨θ₀, hinj⟩
  have hθP : ∀ v, θ v ∈ P ↔ ∃ u, g₀ (Fin.castAdd n u) = v := fun v => by
    refine ⟨fun hv => ?_, fun ⟨u, hu⟩ => hu ▸ (show θ₀ _ ∈ P from (hθbot u).symm ▸ hPι u)⟩
    rcases hcases v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨a, rfl⟩
    · exact absurd (hθold b ▸ hv : τ (φ b) ∈ P) (hτP b)
  refine ⟨θ, fun y => if y ∈ P then y else τ.symm y, hθbot, hθP, fun b => ?_, ?_⟩
  · simp only [show θ (g₁ b) = τ (φ b) from hθold b, if_neg (hτP b), Equiv.symm_apply_apply]
  let r : V → ℕ := fun v => if hv : ∃ u, φ (ι u) = v then n - hv.choose.val else 0
  have hrι : ∀ u, r (φ (ι u)) = n - u.val := fun u => by
    have hv : ∃ u', φ (ι u') = φ (ι u) := ⟨u, rfl⟩
    simp only [r, dif_pos hv]
    rw [h.injective (φ.injective hv.choose_spec)]
  set K := rename φ (baseFaces T)
  have hK : IsFiniteComplex K :=
    (isFiniteComplex_of_isComplex (PreAbstractSimplicialComplex.isComplex_baseFaces T)).rename φ
  -- membership in `K` of a set of boundary vertices
  have hKι : ∀ u : Finset (Fin n), u.Nonempty →
      (u.image (φ ∘ ι) ∈ K ↔ u ∈ S.faces) := fun u hu => by
    rw [← h.full, ← image_image]
    refine ((image_injective φ.injective).mem_set_image).trans ⟨fun hm => ?_, Or.inr⟩
    exact hm.resolve_left (image_nonempty.2 hu).ne_empty
  have hsym : ∀ B : Finset (Fin n), (B.image fun b => τ (φ (ι b))).biUnion
      (fun y => ({τ.symm y} : Finset V)) = B.image (φ ∘ ι) := fun B => by
    ext
    simp [eq_comm]
  have hstair : rename θ (baseFaces U) =
      staircase P (boundaryPart P K) (fun y => {τ.symm y}) r (rename τ K) := by
    have hA : ∀ A B : Finset (Fin n),
        ((A.image (Fin.castAdd n) ∪ B.image (Fin.natAdd n)).image g₀).image θ =
          A.image (φ ∘ ι) ∪ B.image fun b => τ (φ (ι b)) := fun A B => by
      rw [image_union, image_union, image_image, image_image, image_image, image_image]
      congr 1
      · exact image_congr fun a _ => hθbot a
      · exact image_congr fun b _ => (congrArg θ₀ (h.comm b)).trans (hθold (ι b))
    have hproj : ∀ A B : Finset (Fin n),
        (A.image (Fin.castAdd n) ∪ B.image (Fin.natAdd n)).image (prismProj n) = A ∪ B := fun A B => by
      rw [image_union, image_image, image_image,
        show prismProj n ∘ Fin.castAdd n = id from funext (prismProj_castAdd n),
        show prismProj n ∘ Fin.natAdd n = id from funext (prismProj_natAdd n), image_id, image_id]
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases hu with rfl | hu
      · exact (mem_staircase_of_disjoint (by simp)).2 ⟨∅, hK.empty_mem, by simp⟩
      rcases (h.mem_iff u).1 hu with ⟨t, ⟨htS, hord⟩, rfl⟩ | ⟨t, ht, rfl⟩
      · let A := univ.filter fun a => Fin.castAdd n a ∈ t
        let B := univ.filter fun b => Fin.natAdd n b ∈ t
        have et : t = A.image (Fin.castAdd n) ∪ B.image (Fin.natAdd n) := by
          ext x
          induction x using Fin.addCases with
          | left u =>
            simp only [A, B, mem_union, mem_image, mem_filter, mem_univ, true_and]
            exact ⟨fun hu => Or.inl ⟨u, hu, rfl⟩, fun hu => hu.elim
              (fun ⟨a, ha, e⟩ => e ▸ ha) fun ⟨b, _, e⟩ => absurd e.symm (castAdd_ne_natAdd u b)⟩
          | right u =>
            simp only [A, B, mem_union, mem_image, mem_filter, mem_univ, true_and]
            exact ⟨fun hu => Or.inr ⟨u, hu, rfl⟩, fun hu => hu.elim
              (fun ⟨a, _, e⟩ => absurd e (castAdd_ne_natAdd a u)) fun ⟨b, hb, e⟩ => e ▸ hb⟩
        show (t.image g₀).image θ ∈ _
        rw [et, hA]
        rw [et, hproj] at htS
        have hd1 : (A.image (φ ∘ ι) ∪ B.image fun b => τ (φ (ι b))) \ P =
            B.image fun b => τ (φ (ι b)) := by
          ext x
          simp only [mem_sdiff, mem_union, mem_image, Function.comp_apply]
          constructor
          · rintro ⟨⟨a, -, rfl⟩ | hx, hxP⟩
            exacts [absurd (hPι a) hxP, hx]
          · rintro ⟨b, hb, rfl⟩
            exact ⟨Or.inr ⟨b, hb, rfl⟩, hτP _⟩
        have hd2 : (A.image (φ ∘ ι) ∪ B.image fun b => τ (φ (ι b))) ∩ P = A.image (φ ∘ ι) := by
          ext x
          simp only [mem_inter, mem_union, mem_image, Function.comp_apply]
          constructor
          · rintro ⟨hx | ⟨b, -, rfl⟩, hxP⟩
            exacts [hx, absurd hxP (hτP _)]
          · rintro ⟨a, ha, rfl⟩
            exact ⟨Or.inl ⟨a, ha, rfl⟩, hPι a⟩
        have hAB : (A ∪ B).image (φ ∘ ι) ∈ K :=
          (hKι _ (S.isRelLowerSet_faces htS).1).2 htS
        rw [mem_staircase, hd1, hd2, hsym, ← image_union, mem_boundaryPart]
        refine ⟨⟨B.image (φ ∘ ι), hK.mem_of_subset hAB (image_subset_image subset_union_right),
          image_image⟩, Or.inr ⟨⟨hAB, image_subset_iff.2 fun x _ => hPι x⟩, fun y hy z hz => ?_⟩⟩
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
        simp only [Function.comp_apply, hrι]
        exact Nat.sub_le_sub_left (hord b a (mem_filter.1 hb).2 (mem_filter.1 ha).2) n
      · have e : (t.image g₁).image θ = (t.image φ).image τ := by
          rw [image_image, image_image]
          exact image_congr fun b _ => hθold b
        show (t.image g₁).image θ ∈ _
        rw [e]
        refine (mem_staircase_of_disjoint (disjoint_right.2 fun x hx => ?_)).2
          ⟨_, ⟨t, Or.inr ht, rfl⟩, rfl⟩
        simp only [mem_image] at hx
        obtain ⟨_, ⟨b, -, rfl⟩, rfl⟩ := hx
        exact hτP b
    · intro hs
      obtain ⟨⟨_, ⟨t, ht, rfl⟩, hts⟩, hor⟩ := hs
      have hts' : (t.image φ).image τ = s \ P := hts
      rcases hor with hempty | ⟨hmem, hord⟩
      · refine ⟨t.image g₁, ?_, ?_⟩
        · rcases ht with rfl | ht
          · exact Or.inl (image_empty _)
          · exact Or.inr ((h.mem_iff _).2 (Or.inr ⟨t, ht, rfl⟩))
        · show (t.image g₁).image θ = s
          rw [image_image]
          refine Eq.trans (image_congr fun b _ => hθold b) ?_
          have e := sdiff_union_inter s P
          rw [hempty, union_empty] at e
          rw [← e, ← hts', image_image]
          rfl
      · rw [← hts'] at hmem hord
        rw [mem_boundaryPart] at hmem
        have htP : ∀ b ∈ t, ∃ u, ι u = b := fun b hb => by
          have : φ b ∈ P := hmem.2 (mem_union_right _ (mem_biUnion.2
            ⟨τ (φ b), mem_image_of_mem τ (mem_image_of_mem φ hb), by simp⟩))
          obtain ⟨u, -, hu⟩ := mem_image.1 this
          exact ⟨u, φ.injective hu⟩
        let A := univ.filter fun a => φ (ι a) ∈ s
        let B := univ.filter fun b => ι b ∈ t
        have hBt : B.image ι = t := by
          ext b
          simp only [B, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hb =>
            (htP b hb).imp fun u (hu : ι u = b) => ⟨hu.symm ▸ hb, hu⟩⟩
        have hsP : s ∩ P = A.image (φ ∘ ι) := by
          ext x
          simp only [A, P, mem_inter, mem_image, mem_filter, mem_univ, true_and,
            Function.comp_apply]
          exact ⟨fun ⟨hx, u, hu⟩ => ⟨u, hu.symm ▸ hx, hu⟩,
            fun ⟨u, hu, e⟩ => ⟨e ▸ hu, u, e⟩⟩
        have hsout : s \ P = B.image fun b => τ (φ (ι b)) := by
          rw [← hts', ← hBt, image_image, image_image]
          rfl
        rw [hts', hsout, hsym] at hmem hord
        rw [hsP, ← image_union] at hmem
        rw [hsP] at hord
        have hs_eq : s = A.image (φ ∘ ι) ∪ B.image fun b => τ (φ (ι b)) := by
          rw [← hsP, ← hsout, union_comm, sdiff_union_inter]
        refine ⟨(A.image (Fin.castAdd n) ∪ B.image (Fin.natAdd n)).image g₀, ?_, ?_⟩
        · rcases (A ∪ B).eq_empty_or_nonempty with he | hne
          · rw [union_eq_empty] at he
            exact Or.inl (by simp [he.1, he.2])
          refine Or.inr ((h.mem_iff _).2 (Or.inl ⟨_, ⟨?_, fun b a hb ha => ?_⟩, rfl⟩))
          · rw [hproj]
            exact (hKι _ hne).1 hmem.1
          · have hb' : b ∈ B := by
              rcases mem_union.1 hb with h1 | h1 <;> obtain ⟨x, hx, e⟩ := mem_image.1 h1
              · exact absurd e (castAdd_ne_natAdd x b)
              · exact Fin.natAdd_injective n n e ▸ hx
            have ha' : a ∈ A := by
              rcases mem_union.1 ha with h1 | h1 <;> obtain ⟨x, hx, e⟩ := mem_image.1 h1
              · exact Fin.castAdd_injective n n e ▸ hx
              · exact absurd e.symm (castAdd_ne_natAdd a x)
            have := hord _ (mem_image_of_mem _ hb') _ (mem_image_of_mem _ ha')
            simp only [Function.comp_apply, hrι] at this
            exact Fin.le_def.2 (by omega)
        · show Finset.image θ _ = s
          rw [hA, ← hs_eq]
  rw [hstair]
  refine folds_staircase_self hK (fun x hx => ?_) (fun x hx => ?_) ?_ fun u hu huK => ?_
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact hτP _
  · obtain ⟨s, -, hs⟩ := hx
    obtain ⟨b, -, rfl⟩ := mem_image.1 (hs.symm ▸ mem_singleton_self x)
    exact hτP b
  · intro x hx y hy e
    simp only [P, coe_image, Set.mem_image, Function.comp_apply, coe_univ, Set.mem_univ,
      true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    rw [hrι, hrι] at e
    rw [Fin.ext (a := a) (b := b) (by omega)]
  · obtain ⟨w, -, rfl⟩ := mem_image.1 hu
    obtain ⟨a, l, hl, hbij, hbd⟩ := hfan w
    obtain ⟨d, hd, hc⟩ := exists_haveCommonSubdivision_link φ (ι w) a hl hbij hbd
    exact hc.isConeable hd (hK.link huK)

omit h in
/-- A point supported in the faces named by `ι` is the extension of a point of the small complex. -/
theorem exists_eq_extend {n M : ℕ} {S : AbstractSimplicialComplex (Fin n)}
    {U : AbstractSimplicialComplex (Fin M)} {j : Fin n → Fin M} (hj : Function.Injective j)
    (hfull : ∀ s, s.image j ∈ U.faces ↔ s ∈ S.faces) {x : Fin M → ℝ}
    (hx : x ∈ Canon.geometricRealization U) (hsupp : ∀ v, x v ≠ 0 → ∃ u, j u = v) :
    ∃ y ∈ Canon.geometricRealization S, Function.extend j y 0 = x := by
  classical
  refine ⟨fun u => x (j u), ?_, funext fun v => ?_⟩
  · obtain ⟨s, hs, ⟨hx0, hx1⟩, hxs⟩ := Set.mem_iUnion₂.1 hx
    let s' := (univ.filter (fun v => x v ≠ 0)).preimage j hj.injOn
    have e : s'.image j = univ.filter (fun v => x v ≠ 0) := by
      ext v
      simp only [s', mem_image, mem_preimage, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu,
        fun hv => (hsupp v hv).imp fun u (hu : j u = v) => ⟨hu.symm ▸ hv, hu⟩⟩
    have hmem := support_mem_faces hx
    refine Set.mem_iUnion₂.2 ⟨s', (hfull _).1 (e.symm ▸ hmem), ⟨fun u => hx0 _, ?_⟩, fun u hu => ?_⟩
    · rw [← hx1, ← sum_image hj.injOn]
      refine sum_subset (subset_univ _) fun v _ hv => by_contra fun hne => hv ?_
      exact mem_image.2 ((hsupp v hne).imp fun u hu => ⟨mem_univ u, hu⟩)
    · simpa [s'] using hu
  · by_cases hv : ∃ u, j u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [hj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hv]
      exact (not_not.1 (mt (hsupp v) hv)).symm

omit h [Infinite V] in
/-- A point supported in the outer end and a homeomorphism that is the identity there: the names
over the boundary are kept. -/
theorem image_support_eq_of_collar {N' M' : ℕ} {T' : AbstractSimplicialComplex (Fin N')}
    {U' : AbstractSimplicialComplex (Fin M')} {ι' : Fin n → Fin N'}
    {g₀' : Fin (n + n) → Fin M'} {g₁' : Fin N' → Fin M'} (h : IsCollared S T U ι g₀ g₁)
    (h' : IsCollared S T' U' ι' g₀' g₁') {P : Finset V} (θ : Fin M ↪ V) (θ' : Fin M' ↪ V)
    (hθ : ∀ u, θ (g₀ (Fin.castAdd n u)) = θ' (g₀' (Fin.castAdd n u)))
    (hθP : ∀ v, θ v ∈ P → ∃ u, g₀ (Fin.castAdd n u) = v)
    (hθP' : ∀ v, θ' v ∈ P → ∃ u, g₀' (Fin.castAdd n u) = v) (g : Canon.PLHomeomorph U U')
    (hg : ∀ y ∈ Canon.geometricRealization S,
      g.toFun (Function.extend (g₀ ∘ Fin.castAdd n) y 0) =
        Function.extend (g₀' ∘ Fin.castAdd n) y 0) {x : Fin M → ℝ}
    (hx : x ∈ Canon.geometricRealization U)
    (hor : (univ.filter (x · ≠ 0)).image θ ⊆ P ∨
      (univ.filter (g.toFun x · ≠ 0)).image θ' ⊆ P) :
    (univ.filter (x · ≠ 0)).image θ = (univ.filter (g.toFun x · ≠ 0)).image θ' := by
  classical
  set j := g₀ ∘ Fin.castAdd n
  set j' := g₀' ∘ Fin.castAdd n
  have hj : Function.Injective j := h.injective₀.comp (Fin.castAdd_injective n n)
  have hj' : Function.Injective j' := h'.injective₀.comp (Fin.castAdd_injective n n)
  have hmem : ∀ y ∈ Canon.geometricRealization S,
      Function.extend j y 0 ∈ Canon.geometricRealization U := fun y hy => by
    obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_iUnion₂.2 ⟨_, (mem_iff_of_collar h s).2 hs,
      TriangulationB.extend_mem_closedFace hj hys⟩
  have hnames : ∀ y : Fin n → ℝ,
      (univ.filter (Function.extend j y 0 · ≠ 0)).image θ =
        (univ.filter (Function.extend j' y 0 · ≠ 0)).image θ' := fun y => by
    have e : ∀ {K : ℕ} {i : Fin n → Fin K}, Function.Injective i →
        univ.filter (fun v => Function.extend i y 0 v ≠ 0) = (univ.filter (y · ≠ 0)).image i :=
      fun {K i} hi => by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_image]
        by_cases hv : ∃ u, i u = v
        · obtain ⟨u, rfl⟩ := hv
          rw [hi.extend_apply]
          exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨w, hw, e⟩ => hi e ▸ hw⟩
        · rw [Function.extend_apply' _ _ _ hv]
          exact iff_of_false (fun h => h rfl) fun ⟨w, _, e⟩ => hv ⟨w, e⟩
    rw [e hj, e hj', image_image, image_image]
    exact image_congr fun u _ => hθ u
  rcases hor with hsub | hsub
  · obtain ⟨y, hy, rfl⟩ := exists_eq_extend hj (mem_iff_of_collar h) hx fun v hv =>
      hθP v (hsub (mem_image_of_mem θ (mem_filter.2 ⟨mem_univ v, hv⟩)))
    rw [hg y hy]
    exact hnames y
  · obtain ⟨y, hy, hyx⟩ := exists_eq_extend hj' (mem_iff_of_collar h') (g.mapsTo hx) fun v hv =>
      hθP' v (hsub (mem_image_of_mem θ' (mem_filter.2 ⟨mem_univ v, hv⟩)))
    obtain rfl : Function.extend j y 0 = x :=
      g.leftInvOn.injOn (hmem y hy) hx ((hg y hy).trans hyx)
    rw [hg y hy]
    exact hnames y

omit h in
/-- Half-space fans at the vertices in `P` make the links there coneable. -/
theorem isConeable_link_of_fan {k : ℕ} {K : AbstractSimplicialComplex (Fin k)} (ψ : Fin k ↪ V)
    {P : Finset V} (hK : ∀ v, ψ v ∈ P → HasBoundaryFan E P K ψ v) :
    ∀ u ∈ P, {u} ∈ rename ψ (baseFaces K) →
      IsConeable P (Pachner.link (rename ψ (baseFaces K)) {u}) := by
  intro u hu huK
  obtain ⟨s, -, hs⟩ := id huK
  obtain ⟨v, -, rfl⟩ := mem_image.1 (hs.symm ▸ mem_singleton_self u)
  obtain ⟨a, l, hl, hbij, hbd⟩ := hK v hu
  obtain ⟨d, hd, hsd⟩ := exists_haveCommonSubdivision_link ψ v a hl hbij hbd
  exact hsd.isConeable hd
    (((isFiniteComplex_of_isComplex
      (PreAbstractSimplicialComplex.isComplex_baseFaces K)).rename ψ).link huK)

end DefectTQFT
