import Canon.InfinityCat.AltSlice
import Canon.Lemmas.Checks.InfinityCat.AltSliceJoin
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# Tests for the alternative slice under a diagram

All tests are stated through the projection `altSlice.forget p` from the slice to `C`.

* The vertices of the slice under `p : K ⟶ C` lying over a vertex `x` of `C` are the cocones
  under `p` with vertex `x`: the maps `K ⊗ Δ[1] ⟶ C` from `p` to the constant map at `x`.
* For every simplicial set `Y`, the maps from `Y` to the slice under `p` are the maps out of the
  alternative join of `K` and `Y` which are `p` on `K`.
* Under a diagram without vertices, the slice is `C` itself: every simplex of `C` is the
  projection of exactly one simplex of the slice.
* In the nerve of a preorder, the slice under `p` is the part of the preorder above `p`: a
  vertex of the slice lies over `x` exactly when `x` is an upper bound of `p`, and two vertices
  of the slice are joined by an edge exactly when the elements that they lie over are ordered.
* In the nerve of the natural numbers, the slice under the vertex `a` has a vertex over `b`
  exactly when `a ≤ b`.
* In the nerve of a preorder, the slice under `p` is the full part of the nerve on the upper
  bounds of `p`: the projection is injective on simplices, and a simplex of the nerve is the
  projection of a simplex of the slice exactly when all its vertices are upper bounds of `p`.
* The slice of the nerve of the natural numbers under its identity diagram has no vertex.
* The slice of the point under any diagram is a point.
* The universal property: maps to the slice are the maps out of the join that are `p` on `K`.
* The projection from the slice of a quasicategory is a left fibration.
* The slice of the nerve of a category under the nerve of a functor is the nerve of Mathlib's
  category of cocones under the functor.
-/

namespace InfinityCat.AltSliceSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

universe u

variable {K C : SSet.{u}} {P : Type u} [Preorder P]

/-- The slice under `p` has a vertex over the vertex `x` of `C` exactly when there is a cocone
under `p` with vertex `x`: a map `K ⊗ Δ[1] ⟶ C` which is `p` over the start vertex of the
interval and constant at `x` over its end vertex. -/
theorem altSlice_vertex_iff_cocone (p : K ⟶ C) (x : C _⦋0⦌) :
    (∃ s : (altSlice p) _⦋0⦌, (altSlice.forget p).app _ s = x) ↔
      ∃ h : K ⊗ Δ[1] ⟶ C, ι₀ ≫ h = p ∧ ι₁ ≫ h = const x := by
  constructor
  · rintro ⟨s, hs⟩
    have hv : s.1.2 = const x :=
      (altSlice.snd_eq_const s).trans (congrArg (fun y => (const y : Δ[0] ⟶ C)) hs)
    clear hs
    obtain ⟨⟨G, v⟩, h₀, h₁⟩ := s
    dsimp only at h₀ h₁ hv
    subst hv
    refine ⟨(lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1]) ≫ G, ?_, ?_⟩
    · rw [ι₀_comp_assoc, h₀, lift_fst_assoc, Category.id_comp]
    · rw [ι₁_comp_assoc, h₁, comp_const, comp_const]
  · rintro ⟨h, rfl, h₁⟩
    refine ⟨⟨⟨(fst K Δ[0] ▷ Δ[1]) ≫ h, const x⟩, ?_, ?_⟩, ?_⟩
    · rw [ι₀_comp_assoc]
    · rw [ι₁_comp_assoc, h₁]
      rfl
    · change yonedaEquiv (const x) = x
      rw [← yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

/-- The universal property of the slice.  For every simplicial set `Y`, the maps from `Y` to the
slice under `p` are the maps out of the alternative join of `K` and `Y` which are `p` on `K`,
given as a cylinder `(K ⊗ Y) ⊗ Δ[1] ⟶ C` with its values on `Y`.  The correspondence takes a map
to its projection to `C` on `Y`, and is natural in `Y`. -/
theorem altSlice_exists_homEquiv (p : K ⟶ C) :
    ∃ e : ∀ Y : SSet.{u}, (Y ⟶ altSlice p) ≃ {Gv : ((K ⊗ Y) ⊗ Δ[1] ⟶ C) × (Y ⟶ C) //
        ι₀ ≫ Gv.1 = fst K Y ≫ p ∧ ι₁ ≫ Gv.1 = snd K Y ≫ Gv.2},
      (∀ Y f, (e Y f).1.2 = f ≫ altSlice.forget p) ∧
        ∀ Y Y' (i : Y' ⟶ Y) f, (e Y' (i ≫ f)).1.1 = ((K ◁ i) ▷ Δ[1]) ≫ (e Y f).1.1 := by
  let d (Y : SSet.{u}) (Gv : {Gv : ((K ⊗ Y) ⊗ Δ[1] ⟶ C) × (Y ⟶ C) //
      ι₀ ≫ Gv.1 = fst K Y ≫ p ∧ ι₁ ≫ Gv.1 = snd K Y ≫ Gv.2}) : Y ⟶ altSlice p :=
    altSlice.lift Gv.1.1 Gv.1.2 Gv.2.1 Gv.2.2
  have hd (Y : SSet.{u}) : Function.Bijective (d Y) :=
    ⟨fun _ _ h ↦ Subtype.ext (Prod.ext (altSlice.eq_of_lift_eq h).1 (altSlice.eq_of_lift_eq h).2),
      fun f ↦ by
        obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq f
        exact ⟨⟨⟨G, v⟩, h₀, h₁⟩, rfl⟩⟩
  refine ⟨fun Y ↦ (Equiv.ofBijective (d Y) (hd Y)).symm, fun Y f ↦ ?_, fun Y Y' i f ↦ ?_⟩
  · obtain ⟨Gv, rfl⟩ := (hd Y).2 f
    rw [Equiv.ofBijective_symm_apply_apply]
    ext n y
    have h := yonedaEquiv_comp ((yonedaEquiv (n := n.unop)).symm y) Gv.1.2
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  · obtain ⟨Gv, rfl⟩ := (hd Y).2 f
    have h : i ≫ d Y Gv = d Y' ⟨⟨((K ◁ i) ▷ Δ[1]) ≫ Gv.1.1, i ≫ Gv.1.2⟩,
        by rw [ι₀_comp_assoc, Gv.2.1, whiskerLeft_fst_assoc],
        by rw [ι₁_comp_assoc, Gv.2.2, whiskerLeft_snd_assoc]⟩ :=
      altSlice.comp_lift i _ _ _ _
    rw [h, Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_symm_apply_apply]

/-- Under a diagram without vertices the slice is the ambient simplicial set: every simplex of
`C` is the projection of exactly one simplex of the slice. -/
theorem altSlice_existsUnique_of_isEmpty [IsEmpty (K _⦋0⦌)] (p : K ⟶ C)
    {n : SimplexCategoryᵒᵖ} (x : C.obj n) :
    ∃! s : (altSlice p).obj n, (altSlice.forget p).app n s = x := by
  have h₁ : IsEmpty ((K ⊗ stdSimplex.obj n.unop) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (stdSimplex.obj n.unop) _⦋0⦌))
  have h₂ : IsEmpty (((K ⊗ stdSimplex.obj n.unop) ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty ((K ⊗ stdSimplex.obj n.unop) _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
  refine ⟨⟨⟨(fst _ _ ≫ fst _ _) ≫ p, yonedaEquiv.symm x⟩, hom_ext_of_isEmpty_vertex _ _,
    hom_ext_of_isEmpty_vertex _ _⟩, yonedaEquiv.apply_symm_apply x, ?_⟩
  rintro ⟨⟨G, w⟩, h₀, h₁⟩ hw
  exact altSlice.obj_ext (hom_ext_of_isEmpty_vertex _ _)
    (yonedaEquiv.injective (hw.trans (yonedaEquiv.apply_symm_apply x).symm))

/-- In the nerve of a preorder, the slice under `p` has a vertex over `x` exactly when `x` is
an upper bound of the vertices of `p`. -/
theorem altSlice_nerve_vertex_iff (p : K ⟶ nerve P) (x : P) :
    (∃ s : (altSlice p) _⦋0⦌, (altSlice.forget p).app _ s = nerveEquiv.symm x) ↔
      ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ≤ x := by
  constructor
  · rintro ⟨s, hs⟩ k
    have h := altSlice.nerve_le_proj s k
    rw [show (altSlice.proj p).app _ s = nerveEquiv.symm x from hs,
      nerveEquiv.apply_symm_apply] at h
    exact h
  · intro hx
    exact altSlice.nerve_exists_vertex x hx

/-- In the nerve of a preorder, two vertices of the slice under `p` are joined by an edge
exactly when the elements that they lie over are ordered. -/
theorem altSlice_nerve_nonempty_edge_iff (p : K ⟶ nerve P) (s t : (altSlice p) _⦋0⦌) :
    Nonempty (Edge s t) ↔
      nerveEquiv ((altSlice.forget p).app _ s) ≤ nerveEquiv ((altSlice.forget p).app _ t) :=
  altSlice.nerve_nonempty_edge_iff s t

/-- In the nerve of the natural numbers, the slice under the vertex `a` has a vertex over `b`
exactly when `a ≤ b`. -/
theorem altSlice_nerve_nat_vertex_iff (a b : ℕ) :
    (∃ s : (altSlice (const (nerveEquiv.symm a) : (Δ[0] : SSet.{0}) ⟶ nerve ℕ)) _⦋0⦌,
      (altSlice.forget (const (nerveEquiv.symm a) : (Δ[0] : SSet.{0}) ⟶ nerve ℕ)).app _ s =
        nerveEquiv.symm b) ↔ a ≤ b := by
  rw [altSlice_nerve_vertex_iff]
  constructor
  · intro h
    exact (le_of_eq ((nerveEquiv.apply_symm_apply a).symm.trans (congrArg nerveEquiv
      (const_app_zero (Y := nerve ℕ) (nerveEquiv.symm a) _).symm))).trans
        (h (stdSimplex.obj₀Equiv.symm 0))
  · intro h k
    exact (le_of_eq ((congrArg nerveEquiv
      (const_app_zero (Y := nerve ℕ) (nerveEquiv.symm a) k)).trans
        (nerveEquiv.apply_symm_apply a))).trans h

/-- In the nerve of a preorder, the slice under a diagram is a part of the nerve: a simplex
of the slice is determined by its projection. -/
theorem altSlice_nerve_forget_injective (p : K ⟶ nerve P) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((altSlice.forget p).app n) :=
  fun _ _ h ↦ altSlice.nerve_obj_ext (yonedaEquiv.injective h)

/-- In the nerve of a preorder, a simplex `x` of the nerve is the projection of a simplex of
the slice under `p` exactly when every vertex of `x` is an upper bound of the vertices of
`p`. -/
theorem altSlice_nerve_simplex_iff (p : K ⟶ nerve P) {n : SimplexCategoryᵒᵖ}
    (x : (nerve P).obj n) :
    (∃ s : (altSlice p).obj n, (altSlice.forget p).app n s = x) ↔
      ∀ (k : K _⦋0⦌) (a : (stdSimplex.obj n.unop) _⦋0⦌),
        nerveEquiv (p.app _ k) ≤ nerveEquiv ((yonedaEquiv.symm x).app _ a) := by
  constructor
  · rintro ⟨s, rfl⟩ k a
    have h := altSlice.nerve_le s k a
    rwa [show s.1.2 = yonedaEquiv.symm ((altSlice.forget p).app n s) from
      (yonedaEquiv.symm_apply_apply _).symm] at h
  · intro hx
    obtain ⟨s, hs⟩ := altSlice.nerve_exists_obj (p := p) (yonedaEquiv.symm x) hx
    exact ⟨s, (congrArg yonedaEquiv hs).trans (yonedaEquiv.apply_symm_apply x)⟩

/-- The slice of the nerve of the natural numbers under its identity diagram has no vertex:
no natural number is an upper bound of all natural numbers. -/
theorem altSlice_nerve_nat_id_isEmpty : IsEmpty ((altSlice (𝟙 (nerve ℕ))) _⦋0⦌) := by
  refine ⟨fun s ↦ ?_⟩
  have h := (altSlice_nerve_vertex_iff (𝟙 (nerve ℕ))
    (nerveEquiv ((altSlice.forget (𝟙 (nerve ℕ))).app _ s))).1
      ⟨s, (nerveEquiv.symm_apply_apply _).symm⟩
  have h' : nerveEquiv (nerveEquiv.symm
      (nerveEquiv ((altSlice.forget (𝟙 (nerve ℕ))).app _ s) + 1)) ≤
        nerveEquiv ((altSlice.forget (𝟙 (nerve ℕ))).app _ s) :=
    h (nerveEquiv.symm (nerveEquiv ((altSlice.forget (𝟙 (nerve ℕ))).app _ s) + 1))
  rw [nerveEquiv.apply_symm_apply] at h'
  exact absurd h' (Nat.not_succ_le_self _)

/-- The slice of the point under any diagram is a point: it has exactly one simplex in every
dimension. -/
theorem altSlice_point_unique (p : K ⟶ (Δ[0] : SSet.{u})) (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((altSlice p).obj n)) :=
  ⟨⟨⟨⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.from _⟩,
    stdSimplex.isTerminalObj₀.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩,
    fun _ ↦ altSlice.obj_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩

/-- Universal property. Let `K ◇ Y` be the join: the cylinder on `K ⊗ Y` with its start collapsed
to `K` and its end to `Y`, as a pushout. The maps from `Y` to the slice under `p` are the maps from
`K ◇ Y` to `C` that are `p` on `K`, and the projection to `C` is the restriction to `Y`. -/
theorem altSlice_exists_equiv_join (p : K ⟶ C) {Y J : SSet.{u}} {a : (K ⊗ Y) ⊗ Δ[1] ⟶ J}
    {b : K ⨿ Y ⟶ J} (hJ : IsPushout (coprod.desc (ι₀ : K ⊗ Y ⟶ (K ⊗ Y) ⊗ Δ[1]) ι₁)
      (coprod.map (fst K Y) (snd K Y)) a b) :
    ∃ e : (Y ⟶ altSlice p) ≃ { k : J ⟶ C // coprod.inl ≫ b ≫ k = p },
      ∀ s, coprod.inr ≫ b ≫ (e s).1 = s ≫ altSlice.forget p :=
  Checks.AltSliceJoin.exists_equiv_of_isPushout p hJ

/-- Property. The projection from the slice of a quasicategory is a left fibration. -/
theorem altSlice_leftFibrations_forget [Quasicategory C] (p : K ⟶ C) :
    leftFibrations (altSlice.forget p) :=
  altSlice.leftFibrations_forget p

section Cocones

variable {J D : Type u} [SmallCategory J] [SmallCategory D] (F : J ⥤ D)

/-- The legs of a chain of cocones under `F`. -/
def coconeLegs {n : ℕ} (c : ComposableArrows (Cocone F) n) :
    CategoryTheory.Prod.snd (Fin (n + 1)) J ⋙ F ⟶
      CategoryTheory.Prod.fst (Fin (n + 1)) J ⋙ c ⋙ Cocone.forget F where
  app ij := (c.obj ij.1).ι.app ij.2
  naturality := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨a, f⟩
    exact ((c.obj i').w f).trans ((c.map a).w j).symm

/-- The chain of cocones under `F` given by a chain of objects with compatible legs. -/
def coconeChain {n : ℕ} (τ : ComposableArrows D n)
    (α : CategoryTheory.Prod.snd (Fin (n + 1)) J ⋙ F ⟶
      CategoryTheory.Prod.fst (Fin (n + 1)) J ⋙ τ) : ComposableArrows (Cocone F) n where
  obj i :=
    { pt := τ.obj i
      ι := { app := fun j ↦ α.app (i, j)
             naturality := fun j j' f ↦ by
              simpa using α.naturality (X := (i, j)) (Y := (i, j')) (𝟙 i, f) } }
  map {i i'} f :=
    { hom := τ.map f
      w := fun j ↦ by simpa using (α.naturality (X := (i, j)) (Y := (i', j)) (f, 𝟙 j)).symm }

/-- The map from the nerve of the category of cocones under `F` to the slice under the nerve of
`F`: a chain of cocones goes to the chain of its points with the legs of the cocones. -/
noncomputable def nerveCoconeToAltSlice : nerve (Cocone F) ⟶ altSlice (nerveMap F) where
  app n := ↾fun c ↦ altSlice.simplexMk (n := n.unop.len) (c ⋙ Cocone.forget F) (coconeLegs F c)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ altSlice.obj_ext ?_ ?_
    · let T : Fin (m.unop.len + 1) × J ⥤ Fin (n.unop.len + 1) × J :=
        (SimplexCategory.toCat.map θ.unop).toFunctor.prod (𝟭 J)
      symm
      calc ((nerve J ◁ stdSimplex.map θ.unop) ▷ Δ[1]) ≫
            (prismMap J n.unop.len ▷ Δ[1]) ≫ nerveHomotopy (coconeLegs F c)
        _ = (((nerve J ◁ stdSimplex.map θ.unop) ≫ prismMap J n.unop.len) ▷ Δ[1]) ≫
              nerveHomotopy (coconeLegs F c) := (comp_whiskerRight_assoc _ _ _ _).symm
        _ = ((prismMap J m.unop.len ≫ nerveMap T) ▷ Δ[1]) ≫ nerveHomotopy (coconeLegs F c) :=
            congrArg (fun g ↦ (g ▷ Δ[1]) ≫ nerveHomotopy (coconeLegs F c))
              (whiskerLeft_map_prismMap J θ.unop)
        _ = (prismMap J m.unop.len ▷ Δ[1]) ≫ (nerveMap T ▷ Δ[1]) ≫
              nerveHomotopy (coconeLegs F c) := comp_whiskerRight_assoc _ _ _ _
        _ = _ := congrArg (_ ≫ ·) (whiskerRight_nerveMap_comp_nerveHomotopy T (coconeLegs F c))
    · exact (SSet.yonedaEquiv_symm_naturality_left (X := nerve D) θ.unop
        (c ⋙ Cocone.forget F : ComposableArrows D n.unop.len)).symm

/-- Every simplex of the slice under the nerve of `F` comes from exactly one chain of cocones. -/
theorem nerveCoconeToAltSlice_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((nerveCoconeToAltSlice F).app n) := by
  have hinj : ∀ {τ τ' : ComposableArrows D n.unop.len} {α α'},
      altSlice.simplexMk (F := F) τ α = altSlice.simplexMk τ' α' →
        coconeChain F τ α = coconeChain F τ' α' := fun {τ τ' α α'} h ↦ by
    obtain rfl : τ = τ' := SSet.yonedaEquiv.symm.injective (congrArg (fun s ↦ s.1.2) h)
    rw [altSlice.simplexMk_injective (congrArg _ h)]
  refine ⟨fun c c' h ↦ hinj h, fun s ↦ ?_⟩
  obtain ⟨τ, α, rfl⟩ := altSlice.exists_eq_simplexMk s
  exact ⟨coconeChain F τ α, rfl⟩

/-- Link with Mathlib. The slice of the nerve of a category `D` under the nerve of a functor `F`
to `D` is the nerve of Mathlib's category of cocones under `F`, and the projection to the nerve of
`D` sends a cocone to its point. -/
theorem altSlice_exists_iso_nerve_cocone :
    ∃ e : nerve (Cocone F) ≅ altSlice (nerveMap F),
      e.hom ≫ altSlice.forget (nerveMap F) = nerveMap (Cocone.forget F) := by
  have : ∀ n, IsIso ((nerveCoconeToAltSlice F).app n) := fun n ↦
    (isIso_iff_bijective _).2 (nerveCoconeToAltSlice_bijective F n)
  have : IsIso (nerveCoconeToAltSlice F) := NatIso.isIso_of_isIso_app _
  refine ⟨asIso (nerveCoconeToAltSlice F), ?_⟩
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
  exact Equiv.apply_symm_apply SSet.yonedaEquiv _

end Cocones

end InfinityCat.AltSliceSanity
