import Canon.Export.Higher.RelativeNerve

/-!
# Simplices of the relative nerve in low degrees and over constant chains

A family over all monotone maps into `[n]` is the same as a family over the faces, that is over
the injective ones; a simplex over a constant chain at `i` is a simplex of the value at `i`; a
vertex is an object with a vertex of its value.  The diagram of points gives back the nerve, and
the diagram of empty simplicial sets gives the empty simplicial set.

## Main results

* `Export.RelativeNerveSimplex.existsUnique_family_of_faces`
* `Export.RelativeNerveSimplex.existsUnique_family_const`
* `Export.relativeNerve.vertices_bijective`
* `Export.relativeNerve.edge_source`
* `Export.relativeNerve.proj_bijective_of_unique`
* `Export.relativeNerve.isEmpty_of_isEmpty`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Export

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- A transport along an equality of positions in a chain is the identity. -/
theorem RelativeNerveSimplex.map_app_heq {m : ℕ} (c : ComposableArrows I m)
    {k : SimplexCategoryᵒᵖ} {a b : Fin (m + 1)} (hle : a ≤ b) (h : a = b)
    (y : (F.obj (c.obj a)).obj k) :
    (F.map (c.map (homOfLE hle))).app k y ≍ y := by
  subst h
  rw [Subsingleton.elim (homOfLE hle) (𝟙 _), CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- A transport along an equality of maps into `[n]` is the identity on components. -/
theorem RelativeNerveSimplex.map_family_of_eq {k n : SimplexCategory} (c : ComposableArrows I n.len)
    {P : (k ⟶ n) → Prop}
    (g : ∀ θ : k ⟶ n, P θ → (F.obj (c.obj (θ.toOrderHom (Fin.last k.len)))).obj (op k))
    {θ θ' : k ⟶ n} (h : θ' = θ) (hθ' : P θ') (hθ : P θ)
    (hle : θ'.toOrderHom (Fin.last k.len) ≤ θ.toOrderHom (Fin.last k.len)) :
    (F.map (c.map (homOfLE hle))).app (op k) (g θ' hθ') = g θ hθ := by
  subst h
  rw [Subsingleton.elim (homOfLE hle) (𝟙 _), CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- A compatible family on the injective maps into `[n]`, that is on the nonempty subsets of
`{0, …, n}`, extends in one way to a compatible family on all monotone maps. -/
theorem RelativeNerveSimplex.existsUnique_family_of_faces {n : SimplexCategory}
    (c : ComposableArrows I n.len)
    (f : ∀ (k : SimplexCategory) (θ : k ⟶ n), Function.Injective θ.toOrderHom →
      (F.obj (c.obj (θ.toOrderHom (Fin.last k.len)))).obj (op k))
    (hf : ∀ (k l : SimplexCategory) (ψ : l ⟶ k) (θ : k ⟶ n)
      (hψ : Function.Injective ψ.toOrderHom) (hθ : Function.Injective θ.toOrderHom),
      (F.map (c.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last _))))).app (op l)
          (f l (ψ ≫ θ) (hθ.comp hψ)) =
        (F.obj (c.obj (θ.toOrderHom (Fin.last k.len)))).map ψ.op (f k θ hθ)) :
    ∃! g : ∀ (k : SimplexCategory) (θ : k ⟶ n),
        (F.obj (c.obj (θ.toOrderHom (Fin.last k.len)))).obj (op k),
      (∀ (k l : SimplexCategory) (ψ : l ⟶ k) (θ : k ⟶ n),
        (F.map (c.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last _))))).app (op l)
            (g l (ψ ≫ θ)) =
          (F.obj (c.obj (θ.toOrderHom (Fin.last k.len)))).map ψ.op (g k θ)) ∧
      ∀ k θ (hθ : Function.Injective θ.toOrderHom), g k θ = f k θ hθ := by
  -- the initial segment ending at `j`, and a map into `[n]` corestricted to it
  let seg (j : Fin (n.len + 1)) : ⦋(j : ℕ)⦌ ⟶ n := SimplexCategory.Hom.mk
    ⟨fun a ↦ Fin.castLE j.isLt a, fun a b hab ↦ hab⟩
  have segInj (j : Fin (n.len + 1)) : Function.Injective (seg j).toOrderHom :=
    fun a b h ↦ Fin.ext (congrArg Fin.val h :)
  let res {k : SimplexCategory} (θ : k ⟶ n) :
      k ⟶ ⦋(θ.toOrderHom (Fin.last k.len) : ℕ)⦌ := SimplexCategory.Hom.mk
    ⟨fun a ↦ ⟨θ.toOrderHom a, Nat.lt_succ_of_le (θ.toOrderHom.monotone (Fin.le_last a))⟩,
      fun a b hab ↦ θ.toOrderHom.monotone hab⟩
  have hres {k : SimplexCategory} (θ : k ⟶ n) :
      res θ ≫ seg (θ.toOrderHom (Fin.last k.len)) = θ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  refine ⟨fun k θ ↦ (F.obj _).map (res θ).op (f _ _ (segInj (θ.toOrderHom (Fin.last k.len)))),
    ⟨fun k l ψ θ ↦ ?_, fun k θ hθ ↦ ?_⟩, fun g ⟨hg, hgf⟩ ↦ ?_⟩
  · set i := (ψ ≫ θ).toOrderHom (Fin.last l.len)
    set j := θ.toOrderHom (Fin.last k.len)
    have hij : i ≤ j := θ.toOrderHom.monotone (Fin.le_last _)
    let incl : ⦋(i : ℕ)⦌ ⟶ ⦋(j : ℕ)⦌ := SimplexCategory.Hom.mk
      ⟨fun a ↦ Fin.castLE (Nat.succ_le_succ hij) a, fun a b hab ↦ hab⟩
    have hincl : incl ≫ seg j = seg i := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    have inclInj : Function.Injective incl.toOrderHom :=
      fun a b h ↦ Fin.ext (congrArg Fin.val h :)
    have h := hf ⦋(j : ℕ)⦌ ⦋(i : ℕ)⦌ incl (seg j) inclInj (segInj j)
    refine (NatTrans.naturality_apply (F.map (c.map _)) _ _).trans ?_
    refine (congrArg _ (Eq.trans ?_ h)).trans ?_
    · have : ∀ (θ' : ⦋(i : ℕ)⦌ ⟶ n) (hθ' : Function.Injective θ'.toOrderHom)
          (hle : θ'.toOrderHom (Fin.last _) ≤ j), θ' = seg i →
          (F.map (c.map (homOfLE hij))).app (op ⦋(i : ℕ)⦌) (f _ (seg i) (segInj i)) =
            (F.map (c.map (homOfLE hle))).app (op ⦋(i : ℕ)⦌) (f _ θ' hθ') := by
        rintro _ hθ' hle rfl
        rfl
      exact this (incl ≫ seg j) ((segInj j).comp inclInj) _ hincl
    refine ((F.obj _).map_comp_apply _ _ _).symm.trans ?_
    refine Eq.trans ?_ ((F.obj _).map_comp_apply _ _ _)
    exact congrArg (fun q ↦ (F.obj _).map q _) (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))
  · have resInj : Function.Injective (res θ).toOrderHom :=
      fun a b h ↦ hθ (Fin.ext (congrArg Fin.val h :))
    refine (hf _ _ (res θ) (seg _) resInj (segInj _)).symm.trans ?_
    exact RelativeNerveSimplex.map_family_of_eq c (P := fun θ' ↦ Function.Injective θ'.toOrderHom)
      (f k) (hres θ) _ hθ _
  · funext k θ
    refine Eq.trans ?_ (((hg _ _ (res θ) (seg _)).trans
      (congrArg _ (hgf _ _ (segInj (θ.toOrderHom (Fin.last k.len)))))))
    exact (RelativeNerveSimplex.map_family_of_eq c (P := fun _ ↦ True)
      (fun θ' _ ↦ g k θ') (hres θ) trivial trivial _).symm

/-- A compatible family over the constant chain at `i` is the restrictions of one simplex of
`F i`. -/
theorem RelativeNerveSimplex.existsUnique_family_const {n : SimplexCategory} (i : I)
    (x : (F.obj i).obj (op n)) :
    ∃! g : ∀ (k : SimplexCategory) (_θ : k ⟶ n), (F.obj i).obj (op k),
      (∀ (k l : SimplexCategory) (ψ : l ⟶ k) (θ : k ⟶ n),
        (F.map (𝟙 i)).app (op l) (g l (ψ ≫ θ)) = (F.obj i).map ψ.op (g k θ)) ∧
      g n (𝟙 n) = x := by
  refine ⟨fun k θ ↦ (F.obj i).map θ.op x, ⟨fun k l ψ θ ↦ ?_, ?_⟩, fun g ⟨hg, hgx⟩ ↦ ?_⟩
  · rw [CategoryTheory.Functor.map_id]
    exact (F.obj i).map_comp_apply _ _ _
  · exact (F.obj i).map_id_apply _ _
  · funext k θ
    have h := hg n k θ (𝟙 n)
    rw [CategoryTheory.Functor.map_id, Category.comp_id, hgx] at h
    exact h

namespace relativeNerve

/-- A vertex of the relative nerve is an object of `I` and a vertex of its value. -/
theorem vertices_bijective :
    Function.Bijective (fun s : RelativeNerveSimplex F ⦋0⦌ ↦
      (⟨s.chain.obj 0, s.family ⦋0⦌ (𝟙 _)⟩ : Σ i : I, (F.obj i).obj (op ⦋0⦌))) := by
  refine ⟨fun s t h ↦ ?_, fun ⟨i, x⟩ ↦ ⟨
    { chain := ComposableArrows.mk₀ i
      family := fun k θ ↦ (F.obj i).map θ.op x
      compat := fun k l ψ θ ↦ by
        show (F.map (𝟙 i)).app (op l) _ = _
        rw [CategoryTheory.Functor.map_id]
        exact (F.obj i).map_comp_apply _ _ _ }, ?_⟩⟩
  · obtain ⟨c, g, hg⟩ := s
    obtain ⟨c', g', hg'⟩ := t
    obtain ⟨h₀, hx⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : c = c' := ComposableArrows.ext₀ h₀
    refine RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_))
    have hθ : ∀ j : Fin 1, j = 0 := fun j ↦ Subsingleton.elim _ _
    have key : ∀ g₁ : ∀ (k : SimplexCategory) (θ : k ⟶ ⦋0⦌),
        (F.obj (c.obj (θ.toOrderHom (Fin.last k.len)))).obj (op k),
        (∀ (k l : SimplexCategory) (ψ : l ⟶ k) (θ : k ⟶ ⦋0⦌),
          (F.map (c.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last _))))).app (op l)
              (g₁ l (ψ ≫ θ)) =
            (F.obj (c.obj (θ.toOrderHom (Fin.last k.len)))).map ψ.op (g₁ k θ)) →
        g₁ k θ ≍ (F.obj (c.obj 0)).map θ.op (g₁ ⦋0⦌ (𝟙 _)) := by
      intro g₁ h₁
      have h := h₁ ⦋0⦌ k θ (𝟙 _)
      refine HEq.trans ?_ (heq_of_eq h)
      refine HEq.trans (congr_arg_heq (g₁ k) (Category.comp_id θ)).symm ?_
      exact (RelativeNerveSimplex.map_app_heq c _ (hθ _ |>.trans (hθ _).symm) _).symm
    exact eq_of_heq ((key g hg).trans
      (HEq.trans (heq_of_eq (congrArg _ (eq_of_heq hx))) (key g' hg').symm))
  · exact Sigma.ext rfl (heq_of_eq ((F.obj i).map_id_apply _ x))

/-- In an edge over `f : i ⟶ j` the image under `F f` of the component at the source is the
source of the component at the whole edge, a simplex of `F j`. -/
theorem edge_source (s : RelativeNerveSimplex F ⦋1⦌) :
    (F.map (s.chain.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))).app (op ⦋0⦌)
        (s.family ⦋0⦌ (SimplexCategory.δ 1 ≫ 𝟙 ⦋1⦌)) =
      (F.obj (s.chain.obj 1)).map (SimplexCategory.δ 1).op (s.family ⦋1⦌ (𝟙 _)) :=
  s.compat ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 1) (𝟙 _)

/-- If each value has one simplex in each degree, the projection to the nerve is bijective. -/
theorem proj_bijective_of_unique [∀ (i : I) (k : SimplexCategoryᵒᵖ), Unique ((F.obj i).obj k)]
    (n : SimplexCategoryᵒᵖ) : Function.Bijective ((proj F).app n) :=
  ⟨fun (s t : RelativeNerveSimplex F n.unop) (h : s.chain = t.chain) ↦ by
      obtain ⟨c, g, _⟩ := s
      obtain ⟨c', g', _⟩ := t
      obtain rfl : c = c' := h
      exact RelativeNerveSimplex.ext rfl
        (heq_of_eq (funext fun k ↦ funext fun θ ↦ Subsingleton.elim _ _)),
    fun c ↦ ⟨⟨c, fun _ _ ↦ default, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩, rfl⟩⟩

/-- If no value has a vertex, the relative nerve has no simplex. -/
theorem isEmpty_of_isEmpty [∀ i : I, IsEmpty ((F.obj i).obj (op ⦋0⦌))] (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((relativeNerve F).obj n) :=
  ⟨fun s ↦ isEmptyElim ((show RelativeNerveSimplex F n.unop from s).family ⦋0⦌
    (SimplexCategory.const ⦋0⦌ n.unop 0))⟩

end relativeNerve

end Export
