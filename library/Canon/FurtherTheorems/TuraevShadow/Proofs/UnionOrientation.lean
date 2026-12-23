/-
Orientations of connected manifolds and of unions of complexes.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.SimplicialComplex.StellarMove
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected

/-!
# Orientations of unions

Two orientations of a connected manifold agree up to one sign, and orientations of subcomplexes
that fit along their common facets orient the union.

## Main definitions

* `FurtherTheorems.ShadowExistence.orientationOfCover`: the orientation of a union.

## Main results

* `FurtherTheorems.ShadowExistence.exists_sign_of_isPreconnected`
-/

open Set Geometry Geometry.SimplicialComplex Canon HandleCalculus

noncomputable section

namespace FurtherTheorems.ShadowExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- **Orientations of connected manifolds.**  Two orientations agree up to one sign on a connected
manifold. -/
theorem exists_sign_of_isPreconnected [FiniteDimensional ℝ E] {m : ℕ}
    {Y K K' : SimplicialComplex ℝ E} (hY : Y.IsCombinatorialManifoldWithBoundary (m + 1))
    (hc : IsPreconnected Y.space) (hK : Y.faces ⊆ K.faces) (hK' : Y.faces ⊆ K'.faces)
    (ω : K.Orientation (m + 1)) (ω' : K'.Orientation (m + 1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ g, Y.IsOrderedFace g → ω.toFun g = ε * ω'.toFun g := by
  have hperm : ∀ {ε : ℤ} {g g' : Fin (m + 2) → E}, Function.Injective g' →
      Finset.univ.image g = Finset.univ.image g' → ω.toFun g = ε * ω'.toFun g →
      ω.toFun g' = ε * ω'.toFun g' := fun hg' himg h => by
    obtain ⟨π, rfl⟩ := PreAbstractSimplicialComplex.exists_perm_comp_eq hg' himg
    rw [ω.toFun_comp_perm, ω'.toFun_comp_perm, h]
    ring
  by_cases hne : ∃ g : Fin (m + 2) → E, Y.IsOrderedFace g
  swap
  · exact ⟨1, .inl rfl, fun g hg => absurd ⟨g, hg⟩ hne⟩
  obtain ⟨g₀, hg₀⟩ := hne
  have hcard : ∀ {g : Fin (m + 2) → E}, Y.IsOrderedFace g → (Finset.univ.image g).card = m + 2 :=
    fun hg => by rw [Finset.card_image_of_injective _ hg.1, Finset.card_fin]
  obtain ⟨ε, hε, h₀⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ω.toFun g₀ = ε * ω'.toFun g₀ := by
    rcases ω.toFun_eq_one_or g₀ ⟨hg₀.1, hK hg₀.2⟩ with h | h <;>
      rcases ω'.toFun_eq_one_or g₀ ⟨hg₀.1, hK' hg₀.2⟩ with h' | h'
    exacts [⟨1, by simp [h, h']⟩, ⟨-1, by simp [h, h']⟩, ⟨-1, by simp [h, h']⟩,
      ⟨1, by simp [h, h']⟩]
  refine ⟨ε, hε, fun g hg => ?_⟩
  suffices key : ∀ t, Relation.ReflTransGen (ShareFacet Y (m + 1)) (Finset.univ.image g₀) t →
      ∀ g' : Fin (m + 2) → E, Function.Injective g' → Finset.univ.image g' = t →
        ω.toFun g' = ε * ω'.toFun g' from
    key _ (reflTransGen_shareFacet hY hc hg₀.2 (hcard hg₀) hg.2 (hcard hg)) g hg.1 rfl
  intro t ht
  induction ht with
  | refl => exact fun g' hg' himg => hperm hg' himg.symm h₀
  | @tail a b _ hab ih =>
    obtain ⟨ha, hb, hac, hbc, hcab⟩ := hab
    -- list both simplices from their common facet
    obtain ⟨x, hxa, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (a ∩ b).card < a.card by omega)
    obtain ⟨y, hyb, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (a ∩ b).card < b.card by omega)
    obtain ⟨h, hh, himg⟩ := exists_listing hcab
    have key : ∀ (z : E) (c : Finset E), c.card = m + 2 → a ∩ b ⊆ c → z ∈ c → z ∉ a ∩ b →
        Function.Injective (Fin.cons z h : Fin (m + 2) → E) ∧
          Finset.univ.image (Fin.cons z h : Fin (m + 2) → E) = c := by
      intro z c hcc hsub hz hz'
      have hinj : Function.Injective (Fin.cons z h : Fin (m + 2) → E) :=
        Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hz' (himg ▸ hi ▸ by simp), hh⟩
      refine ⟨hinj, Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ => ?_)
        (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcc])⟩
      exact Fin.cases (by simpa using hz) (fun j => by simpa using hsub (himg ▸ by simp)) i
    obtain ⟨hia, hga⟩ := key x a hac Finset.inter_subset_left hxa hx
    obtain ⟨hib, hgb⟩ := key y b hbc Finset.inter_subset_right hyb hy
    have hxy : x ≠ y := fun e => hx (Finset.mem_inter.2 ⟨hxa, e ▸ hyb⟩)
    have hf : Finset.univ.image h ∈ Y.faces := himg ▸ Y.down_closed ha Finset.inter_subset_left
      (Finset.card_pos.1 (by omega))
    intro g' hg' himg'
    refine hperm hg' (hgb.trans himg'.symm) ?_
    have h1 := ω.opposite x y h hxy (hK hf) ⟨hia, hK (hga.symm ▸ ha)⟩ ⟨hib, hK (hgb.symm ▸ hb)⟩
    have h2 := ω'.opposite x y h hxy (hK' hf) ⟨hia, hK' (hga.symm ▸ ha)⟩ ⟨hib, hK' (hgb.symm ▸ hb)⟩
    have h3 := ih _ hia hga
    rw [h1, h2] at h3
    linarith

/-- **Orientations of unions.**  Orientations of subcomplexes that cover the top simplices orient
the whole complex when they fit at the facets that lie in two of the subcomplexes. -/
def orientationOfCover {n : ℕ} {ι : Type*} [Fintype ι] {M : SimplicialComplex ℝ E}
    {P : ι → SimplicialComplex ℝ E} (hP : ∀ i, (P i).faces ⊆ M.faces)
    (ω : ∀ i, (P i).Orientation n) (hcov : ∀ v : Fin (n + 1) → E, M.IsOrderedFace v →
      ∃ i, (P i).IsOrderedFace v)
    (hopp : ∀ i j, i ≠ j → ∀ (a b : E) (g : Fin n → E),
      (P i).IsOrderedFace (Fin.cons a g : Fin (n + 1) → E) →
      (P j).IsOrderedFace (Fin.cons b g : Fin (n + 1) → E) →
        a ≠ b ∧ (ω i).toFun (Fin.cons a g) = -(ω j).toFun (Fin.cons b g)) :
    M.Orientation n := by
  have hval : ∀ {i} {v : Fin (n + 1) → E}, (P i).IsOrderedFace v →
      ∑ j, (ω j).toFun v = (ω i).toFun v := fun {i v} hv => by
    refine Finset.sum_eq_single i (fun j _ hj => (ω j).toFun_eq_zero v fun hv' => ?_) fun h =>
      absurd (Finset.mem_univ i) h
    have h := Fin.cons_self_tail v
    exact (hopp j i hj (v 0) (v 0) (Fin.tail v) (h.symm ▸ hv') (h.symm ▸ hv)).1 rfl
  exact
  { toFun := fun v => ∑ i, (ω i).toFun v
    toFun_eq_zero := fun v hv => Finset.sum_eq_zero fun i _ =>
      (ω i).toFun_eq_zero v fun h => hv ⟨h.1, hP i h.2⟩
    toFun_eq_one_or := fun v hv => by
      obtain ⟨i, hi⟩ := hcov v hv
      exact hval hi ▸ (ω i).toFun_eq_one_or v hi
    toFun_comp_perm := fun v π => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (ω i).toFun_comp_perm v π
    opposite := fun a b g hab hg ha hb => by
      obtain ⟨i, hi⟩ := hcov _ ha
      obtain ⟨j, hj⟩ := hcov _ hb
      rw [hval hi, hval hj]
      by_cases hij : i = j
      · subst hij
        refine (ω i).opposite a b g hab ((P i).down_closed hi.2 (fun x hx => ?_)
          (M.nonempty_of_mem_faces hg)) hi hj
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_image.2 ⟨k.succ, Finset.mem_univ _, rfl⟩
      · exact (hopp i j hij a b g hi hj).2 }

end FurtherTheorems.ShadowExistence
