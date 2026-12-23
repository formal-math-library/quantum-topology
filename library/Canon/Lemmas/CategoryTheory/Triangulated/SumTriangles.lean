import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# Cofibres of maps from sums of copies of an object

In a triangulated category let `q : x ⟶ y` be the cofibre of maps `a ⟶ x` and `q' : y ⟶ z` that of
maps `a ⟶ y` that lift to `x`.  Then the composite `x ⟶ z` is the cofibre of all these maps to `x`.

## Main results

* `CategoryTheory.Pretriangulated.exists_distinguished_desc`: cofibres of maps from a sum.
* `CategoryTheory.Pretriangulated.exists_distinguished_desc_comp`: the composite.
-/

open CategoryTheory.Limits CategoryTheory.Triangulated

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {a b c x y z : C}

section Sum

variable {ι : Type*} [HasBiproduct fun _ : ι => a] {j : ι → (a ⟶ c)}
  (hj : ∀ N, Function.Bijective fun (φ : c ⟶ N) i => j i ≫ φ)

include hj

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
theorem isIso_biproduct_desc : IsIso (biproduct.desc j) := by
  refine isIso_of_coyoneda_map_bijective _ fun N => ?_
  have hb : Function.Bijective fun (g : (⨁ fun _ : ι => a) ⟶ N) i =>
      biproduct.ι (fun _ : ι => a) i ≫ g :=
    ⟨fun g g' e => biproduct.hom_ext' _ _ (congrFun e), fun g =>
      ⟨biproduct.desc g, funext fun i => biproduct.ι_desc _ _⟩⟩
  refine (hb.of_comp_iff' _).1 ?_
  convert! hj N using 1
  funext f i
  exact biproduct.ι_desc_assoc _ _ _

/-- **The cofibre of maps from a sum.** -/
theorem exists_distinguished_desc {f : c ⟶ x} {q : x ⟶ y} {r : y ⟶ c⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f q r ∈ distTriang C) :
    ∃ δ, Triangle.mk (biproduct.desc fun i => j i ≫ f) q δ ∈ distTriang C := by
  have := isIso_biproduct_desc hj
  let e : (⨁ fun _ : ι => a) ≅ c := asIso (biproduct.desc j)
  refine ⟨r ≫ (shiftFunctor C (1 : ℤ)).map e.inv, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · refine (Category.comp_id _).trans (biproduct.hom_ext' _ _ fun i => ?_)
    exact (biproduct.ι_desc _ _).trans (biproduct.ι_desc_assoc _ _ _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg (_ ≫ ·) ((shiftFunctor C (1 : ℤ)).mapIso e).inv_hom_id).trans
      (Category.comp_id _)

end Sum

/-- The cofibre of a composite, if the second cofibre is that of a map that lifts. -/
theorem exists_distinguished_comp [IsTriangulated C] {f : a ⟶ x} {q : x ⟶ y} {r : y ⟶ a⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f q r ∈ distTriang C) {g : b ⟶ x} {q' : y ⟶ z} {r' : z ⟶ b⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk (g ≫ q) q' r' ∈ distTriang C) :
    ∃ δ, Triangle.mk (biprod.desc f g) (q ≫ q') δ ∈ distTriang C := by
  obtain ⟨w, p, δ, hp⟩ := distinguished_cocone_triangle (biprod.desc f g)
  have o := someOctahedron (biprod.inl_desc f g) (binaryBiproductTriangle_distinguished a b) hp hT
  have h₁ : o.m₁ = g ≫ q := by
    have := biprod.inr ≫= o.comm₁
    simpa using this
  obtain ⟨θ, hθ⟩ : ∃ θ : w ≅ z, o.m₃ ≫ θ.hom = q' := by
    let T := isoTriangleOfIso₁₂ _ _ o.mem hT' (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (h₁.trans (Category.id_comp _).symm))
    exact ⟨Triangle.π₃.mapIso T, T.hom.comm₂.trans (Category.id_comp _)⟩
  refine ⟨θ.inv ≫ δ, isomorphic_distinguished _ hp _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) θ.symm ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (q ≫ q') ≫ θ.inv = 𝟙 _ ≫ p
    rw [← hθ, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, o.comm₃,
      Category.id_comp]
  · change (θ.inv ≫ δ) ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 _) = θ.inv ≫ δ
    rw [Functor.map_id, Category.comp_id]

/-- **The cofibre of a composite** of cofibres of maps from sums. -/
theorem exists_distinguished_desc_comp [IsTriangulated C] {ι κ l : Type*} [Finite ι] [Finite κ]
    [Finite l] {e : ι ⊕ κ → l} (he : Function.Bijective e) {f : l → (a ⟶ x)} {q : x ⟶ y}
    {r : y ⟶ (⨁ fun _ : ι => a)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (biproduct.desc fun i => f (e (.inl i))) q r ∈ distTriang C) {q' : y ⟶ z}
    {r' : z ⟶ (⨁ fun _ : κ => a)⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk (biproduct.desc fun i => f (e (.inr i)) ≫ q) q' r' ∈ distTriang C) :
    ∃ δ, Triangle.mk (biproduct.desc f) (q ≫ q') δ ∈ distTriang C := by
  have h : biproduct.desc (fun i => f (e (.inr i)) ≫ q) =
      biproduct.desc (fun i => f (e (.inr i))) ≫ q := biproduct.hom_ext' _ _ fun i => by simp
  rw [h] at hT'
  obtain ⟨δ, hδ⟩ := exists_distinguished_comp hT hT'
  let e' := Equiv.ofBijective e he
  let j' : ι ⊕ κ → (a ⟶ (⨁ fun _ : ι => a) ⊞ (⨁ fun _ : κ => a)) :=
    Sum.elim (fun i => biproduct.ι (fun _ : ι => a) i ≫ biprod.inl)
      fun i => biproduct.ι (fun _ : κ => a) i ≫ biprod.inr
  have hj (N : C) : Function.Bijective fun (φ : (⨁ fun _ : ι => a) ⊞ (⨁ fun _ : κ => a) ⟶ N) i =>
      j' i ≫ φ := by
    refine ⟨fun φ ψ h => biprod.hom_ext' _ _ (biproduct.hom_ext' _ _ fun i => ?_)
      (biproduct.hom_ext' _ _ fun i => ?_), fun v => ⟨biprod.desc
        (biproduct.desc fun i => v (.inl i)) (biproduct.desc fun i => v (.inr i)), ?_⟩⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrFun h (.inl i)).trans (Category.assoc _ _ _))
    · exact (Category.assoc _ _ _).symm.trans ((congrFun h (.inr i)).trans (Category.assoc _ _ _))
    · funext i
      cases i <;> simp [j']
  obtain ⟨ε, hε⟩ := exists_distinguished_desc
    (j := fun i => j' (e'.symm i))
    (fun N => (e'.arrowCongr (Equiv.refl (a ⟶ N))).bijective.comp (hj N)) hδ
  have hf : (fun i => j' (e'.symm i) ≫ biprod.desc (biproduct.desc fun i => f (e (.inl i)))
      (biproduct.desc fun i => f (e (.inr i)))) = f := by
    funext i
    obtain ⟨i, rfl⟩ := e'.surjective i
    rw [e'.symm_apply_apply]
    cases i <;> simp [j', e']
  exact ⟨ε, hf ▸ hε⟩

end CategoryTheory.Pretriangulated
