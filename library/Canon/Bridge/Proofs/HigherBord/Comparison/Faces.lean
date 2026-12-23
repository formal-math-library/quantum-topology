import Canon.Bridge.Proofs.HigherBord.Comparison.Families
import Canon.Bridge.Proofs.HigherBord.Comparison.Retraction
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.SimplexPoints

/-!
# Families on unions of faces

A map from a subcomplex of a standard simplex to smooth families is one function on the extended
simplex, read on each simplex of the subcomplex.  A function on the extended simplex which is a
family on the face hyperplanes gives one on the extended simplex by composition with a retraction
onto them.

## Main results

* `HigherBord.FamilyModel.exists_value`: the function.
* `HigherBord.FamilyModel.comp_retraction_face`: the families on the preimages of the hyperplanes.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory Set

namespace HigherBord

namespace ExtSimplex

variable {a m n : ℕ}

/-- The maps of extended simplices of a composite of maps of vertices. -/
theorem map_toOrderHom_comp (γ : ⦋a⦌ ⟶ ⦋m⦌) (α : ⦋m⦌ ⟶ ⦋n⦌) (t : ExtSimplex a) :
    map (γ ≫ α).toOrderHom t = map α.toOrderHom (map γ.toOrderHom t) :=
  map_comp γ.toOrderHom α.toOrderHom t

/-- A point of a face hyperplane lies on a face avoiding its vertex. -/
theorem nonempty_erase_of_eq_zero {s : ExtSimplex n} {j : Fin (n + 1)} (hj : s.1 j = 0) :
    (Finset.univ.erase j).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have := Finset.add_sum_erase Finset.univ s.1 (Finset.mem_univ j)
  rw [h, Finset.sum_empty, hj, s.2] at this
  norm_num at this

/-- The vertices at which a point has non-zero coordinates. -/
theorem exists_support (s : ExtSimplex n) :
    ∃ (m : ℕ) (δ : ⦋m⦌ ⟶ ⦋n⦌) (u : ExtSimplex m), Function.Injective δ.toOrderHom ∧
      range δ.toOrderHom = {j | s.1 j ≠ 0} ∧ map δ.toOrderHom u = s := by
  classical
  have hne : (Finset.univ.filter fun j ↦ s.1 j ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ not_not.1 (h (Finset.mem_univ j))
    rw [s.2] at this
    exact one_ne_zero this
  obtain ⟨m, δ, hδ, hr⟩ := Canon.TopologicalSimplex.exists_face_range _ hne
  have hr' : range δ.toOrderHom = {j | s.1 j ≠ 0} := by simpa using hr
  obtain ⟨u, hu, -⟩ := exists_map_eq hδ s fun j hj ↦ by
    by_contra h
    exact hj (hr'.symm ▸ h : j ∈ range δ.toOrderHom)
  exact ⟨m, δ, u, hδ, hr', hu⟩

end ExtSimplex

namespace FamilyModel

variable {F : FamilyModel} {n : ℕ}

/-- A map from a subcomplex of a standard simplex to smooth families is read off one function on
the extended simplex. -/
theorem exists_value {K : (Δ[n] : SSet.{0}).Subcomplex} (φ : (K : SSet.{0}) ⟶ F.smooth)
    (a₀ : F.Member) :
    ∃ b : ExtSimplex n → F.Member, ∀ (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌)
      (h : SSet.stdSimplex.objEquiv.symm α ∈ K.obj (op ⦋m⦌)),
      b ∘ ExtSimplex.map α.toOrderHom = (φ.app (op ⦋m⦌) ⟨_, h⟩).1 := by
  classical
  let f {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (h : SSet.stdSimplex.objEquiv.symm α ∈ K.obj (op ⦋m⦌)) :
      ExtSimplex m → F.Member := (φ.app (op ⦋m⦌) ⟨_, h⟩).1
  have hf : ∀ {a m : ℕ} (γ : ⦋a⦌ ⟶ ⦋m⦌) (α : ⦋m⦌ ⟶ ⦋n⦌) (h h'),
      f (γ ≫ α) h' = f α h ∘ ExtSimplex.map γ.toOrderHom := fun γ α h _ ↦
    congrArg Subtype.val (NatTrans.naturality_apply φ γ.op ⟨_, h⟩)
  -- the value at a point is taken on the simplex of its non-zero coordinates
  let q : ExtSimplex n → F.Member := fun s ↦
    if h : SSet.stdSimplex.objEquiv.symm (ExtSimplex.exists_support s).choose_spec.choose ∈
        K.obj (op ⦋(ExtSimplex.exists_support s).choose⦌)
    then f _ h (ExtSimplex.exists_support s).choose_spec.choose_spec.choose
    else a₀
  refine ⟨q, fun m α h ↦ funext fun t ↦ ?_⟩
  show q (ExtSimplex.map α.toOrderHom t) = f α h t
  obtain ⟨hδ, hr, hu⟩ :=
    (ExtSimplex.exists_support (ExtSimplex.map α.toOrderHom t)).choose_spec.choose_spec.choose_spec
  simp only [q]
  generalize (ExtSimplex.exists_support
    (ExtSimplex.map α.toOrderHom t)).choose_spec.choose_spec.choose = u at hu ⊢
  generalize (ExtSimplex.exists_support
    (ExtSimplex.map α.toOrderHom t)).choose_spec.choose = δ at hδ hr u hu ⊢
  obtain ⟨r, μ, hμ, hμr⟩ := Canon.TopologicalSimplex.exists_face_range
    (Finset.univ.image α.toOrderHom) (Finset.univ_nonempty.image _)
  have hμr' : range μ.toOrderHom = range α.toOrderHom := by simpa using hμr
  obtain ⟨e, he⟩ := Canon.TopologicalSimplex.exists_factor μ hμ α hμr'.ge
  obtain ⟨s, hs⟩ : ∃ s : ⦋r⦌ ⟶ ⦋m⦌, s ≫ α = μ := by
    have hsurj : ∀ k, ∃ i, α.toOrderHom i = μ.toOrderHom k := fun k ↦ hμr'.le ⟨k, rfl⟩
    choose g hg using hsurj
    refine ⟨SimplexCategory.Hom.mk ⟨g, fun i j hij ↦ le_of_not_gt fun hlt ↦ ?_⟩, ?_⟩
    · have h1 : α.toOrderHom (g j) ≤ α.toOrderHom (g i) := α.toOrderHom.monotone hlt.le
      rw [hg, hg] at h1
      rcases hij.lt_or_eq with h | h
      · exact absurd ((μ.toOrderHom.monotone.strictMono_of_injective hμ) h) h1.not_gt
      · exact absurd (h ▸ hlt) (lt_irrefl _)
    · ext k : 3
      exact hg k
  have hμK : SSet.stdSimplex.objEquiv.symm μ ∈ K.obj (op ⦋r⦌) := hs ▸ K.map s.op h
  obtain ⟨γ, hγ⟩ := Canon.TopologicalSimplex.exists_factor μ hμ δ (by
    rw [hμr', hr]
    exact fun j hj ↦ not_not.1 fun hn ↦ hj (ExtSimplex.map_eq_zero_of_notMem_range t hn))
  have hδK : SSet.stdSimplex.objEquiv.symm δ ∈ K.obj _ := hγ ▸ K.map γ.op hμK
  rw [dif_pos hδK]
  have hpt : ExtSimplex.map γ.toOrderHom u = ExtSimplex.map e.toOrderHom t :=
    ExtSimplex.map_injective hμ (by
      rw [← ExtSimplex.map_toOrderHom_comp, hγ, hu, ← ExtSimplex.map_toOrderHom_comp, he])
  subst hγ he
  rw [hf γ μ hμK hδK, hf e μ hμK h, Function.comp_apply, Function.comp_apply, hpt]

/-- A property of functions which restricts along continuous maps holds on the preimage of a
face hyperplane under a map of extended simplices, of a function having it on that face. -/
theorem comp_retraction_face {p : ∀ {P : Type} [TopologicalSpace P], (P → F.Member) → Prop}
    (hp : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {v : P → F.Member}, p v →
      ∀ φ : C(Q, P), p (v ∘ φ))
    {b : ExtSimplex n → F.Member} {P : Type} [TopologicalSpace P] (r : C(P, ExtSimplex n))
    (j : Fin (n + 1)) (hr : ∀ x, (r x).1 j = 0) {m : ℕ} {δ : ⦋m⦌ ⟶ ⦋n⦌}
    (hδ : Function.Injective δ.toOrderHom) (hj : range δ.toOrderHom = {i | i ≠ j})
    (hb : p (b ∘ ExtSimplex.map δ.toOrderHom)) : p (b ∘ r) := by
  have hsupp : ∀ x, ∀ i ∉ range δ.toOrderHom, (r x).1 i = 0 := fun x i hi ↦ by
    rw [hj, mem_ofPred_eq, not_not] at hi
    exact hi ▸ hr x
  choose t ht ht' using fun x ↦ ExtSimplex.exists_map_eq hδ (r x) (hsupp x)
  have hc : Continuous t := continuous_induced_rng.2 <|
    (show Subtype.val ∘ t = fun x ↦ (r x).1 ∘ δ.toOrderHom from funext ht') ▸
      continuous_pi fun i ↦ (continuous_apply _).comp (continuous_subtype_val.comp r.continuous)
  have e : b ∘ r = (b ∘ ExtSimplex.map δ.toOrderHom) ∘ (⟨t, hc⟩ : C(P, ExtSimplex m)) :=
    funext fun x ↦ (congrArg b (ht x)).symm
  rw [e]
  exact hp hb _

end FamilyModel

end HigherBord
