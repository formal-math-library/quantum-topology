import Canon.Export.Higher.RelativeNerve
import Canon.Lemmas.Export.Higher.RelativeNerveExamples
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift

/-!
# Tests for the relative nerve

* `existsUnique_simplex_of_nonempty_subsets`, `existsUnique_family_of_nonempty_subsets`: a
  simplex is given by its components on nonempty subsets, that is on injective maps.
* `existsUnique_family_over_constant_chain`: the fibre over an object is its value.
* `bijective_over_point`: over the one-object category it is the single value.
* `bijective_vertices`, `edge_source_eq`: vertices are objects with a vertex of their values; in
  an edge the image of the component at the source is the source of the component at the edge.
* `bijective_proj_of_unique`, `isEmpty_of_isEmpty_values`: the diagram of points gives the
  nerve, the empty diagram the empty simplicial set.
* `proj_app_eq_chain`, `nonempty_fibre_proj_equiv`: the projection takes the chain, and its fibre
  over an object is the value there.
* `exists_map_of_natTrans`: the relative nerve is functorial in the diagram, over the nerve.
* `bijective_prodMk_of_constant`, `snd_map_of_constant`: for the constant diagram at `K` the
  relative nerve is the nerve times `K`, degree by degree and naturally.
-/

namespace Export.RelativeNerveSanity

open CategoryTheory Simplicial Opposite

universe u

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- A compatible family on injective maps extends uniquely to all monotone maps. -/
theorem existsUnique_family_of_nonempty_subsets {n : SimplexCategory}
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
      ∀ k θ (hθ : Function.Injective θ.toOrderHom), g k θ = f k θ hθ :=
  RelativeNerveSimplex.existsUnique_family_of_faces c f hf

/-- **A simplex over a chain is its components on nonempty subsets.**  For a chain `c` and
components on the injective maps into `[n]` that agree along injective maps there is exactly one
simplex with chain `c` and these components. -/
theorem existsUnique_simplex_of_nonempty_subsets {n : SimplexCategory}
    (c : ComposableArrows I n.len)
    (f : ∀ (k : SimplexCategory) (θ : k ⟶ n), Function.Injective θ.toOrderHom →
      (F.obj (c.obj (θ.toOrderHom (Fin.last k.len)))).obj (op k))
    (hf : ∀ (k l : SimplexCategory) (ψ : l ⟶ k) (θ : k ⟶ n)
      (hψ : Function.Injective ψ.toOrderHom) (hθ : Function.Injective θ.toOrderHom),
      (F.map (c.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last _))))).app (op l)
          (f l (ψ ≫ θ) (hθ.comp hψ)) =
        (F.obj (c.obj (θ.toOrderHom (Fin.last k.len)))).map ψ.op (f k θ hθ)) :
    ∃! s : RelativeNerveSimplex F n,
      s.chain = c ∧ ∀ k θ (hθ : Function.Injective θ.toOrderHom), s.family k θ ≍ f k θ hθ := by
  obtain ⟨g, ⟨hg, hgf⟩, hu⟩ := existsUnique_family_of_nonempty_subsets c f hf
  refine ⟨⟨c, g, hg⟩, ⟨rfl, fun k θ hθ ↦ heq_of_eq (hgf k θ hθ)⟩, ?_⟩
  rintro ⟨c', g', hg'⟩ ⟨hc, h⟩
  change c' = c at hc
  subst hc
  obtain rfl : g' = g := hu g' ⟨hg', fun k θ hθ ↦ eq_of_heq (h k θ hθ)⟩
  rfl

/-- A vertex is an object with a vertex of its value. -/
theorem bijective_vertices :
    Function.Bijective (fun s : RelativeNerveSimplex F ⦋0⦌ ↦
      (⟨s.chain.obj 0, s.family ⦋0⦌ (𝟙 _)⟩ : Σ i : I, (F.obj i).obj (op ⦋0⦌))) :=
  relativeNerve.vertices_bijective

/-- Over a constant chain at `i` the compatible families are the simplices of the value at `i`:
the fibre of the projection over `i` is `F i`. -/
theorem existsUnique_family_over_constant_chain {n : SimplexCategory} (i : I)
    (x : (F.obj i).obj (op n)) :
    ∃! g : ∀ (k : SimplexCategory) (_θ : k ⟶ n), (F.obj i).obj (op k),
      (∀ (k l : SimplexCategory) (ψ : l ⟶ k) (θ : k ⟶ n),
        (F.map (𝟙 i)).app (op l) (g l (ψ ≫ θ)) = (F.obj i).map ψ.op (g k θ)) ∧
      g n (𝟙 n) = x :=
  RelativeNerveSimplex.existsUnique_family_const i x

/-- The source condition on an edge. -/
theorem edge_source_eq (s : RelativeNerveSimplex F ⦋1⦌) :
    (F.map (s.chain.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))).app (op ⦋0⦌)
        (s.family ⦋0⦌ (SimplexCategory.δ 1 ≫ 𝟙 ⦋1⦌)) =
      (F.obj (s.chain.obj 1)).map (SimplexCategory.δ 1).op (s.family ⦋1⦌ (𝟙 _)) :=
  relativeNerve.edge_source s

/-- For a diagram of points the projection is bijective. -/
theorem bijective_proj_of_unique [∀ (i : I) (k : SimplexCategoryᵒᵖ), Unique ((F.obj i).obj k)]
    (n : SimplexCategoryᵒᵖ) : Function.Bijective ((relativeNerve.proj F).app n) :=
  relativeNerve.proj_bijective_of_unique n

/-- The fibre of the projection over an object is the value there: the simplices whose chain is
constant at `i` correspond to the simplices of `F i`. -/
theorem nonempty_fibre_proj_equiv (i : I) (n : SimplexCategory) :
    Nonempty ({s : RelativeNerveSimplex F n //
      (relativeNerve.proj F).app (op n) s = (Functor.const _).obj i} ≃ (F.obj i).obj (op n)) := by
  choose g hg hu using fun x ↦ existsUnique_family_over_constant_chain (F := F) (n := n) i x
  let e : (F.obj i).obj (op n) → {s : RelativeNerveSimplex F n //
      (relativeNerve.proj F).app (op n) s = (Functor.const _).obj i} := fun x ↦
    ⟨⟨(Functor.const _).obj i, g x, (hg x).1⟩, rfl⟩
  refine ⟨(Equiv.ofBijective e ⟨fun x y h ↦ ?_, ?_⟩).symm⟩
  · injection Subtype.mk.inj h with _ hf
    exact (hg x).2.symm.trans ((congrArg (fun f ↦ f n (𝟙 n)) hf).trans (hg y).2)
  · rintro ⟨⟨c, f, hf⟩, h⟩
    change c = (Functor.const _).obj i at h
    subst h
    have : f = g (f n (𝟙 n)) := hu _ f ⟨hf, rfl⟩
    exact ⟨f n (𝟙 n), Subtype.ext (RelativeNerveSimplex.ext rfl (heq_of_eq this.symm))⟩

/-- For an empty diagram there is no simplex. -/
theorem isEmpty_of_isEmpty_values [∀ i : I, IsEmpty ((F.obj i).obj (op ⦋0⦌))]
    (n : SimplexCategoryᵒᵖ) : IsEmpty ((relativeNerve F).obj n) :=
  relativeNerve.isEmpty_of_isEmpty n

/-- A natural transformation of diagrams gives a map over the nerve, applying it componentwise. -/
theorem exists_map_of_natTrans {G : I ⥤ SSet.{u}} (α : F ⟶ G) :
    ∃ m : relativeNerve F ⟶ relativeNerve G, m ≫ relativeNerve.proj G = relativeNerve.proj F ∧
      ∀ (n : SimplexCategory) (s : RelativeNerveSimplex F n) (k : SimplexCategory) (θ : k ⟶ n),
        (show RelativeNerveSimplex G n from m.app (op n) s).family k θ ≍
          (α.app (s.chain.obj (θ.toOrderHom (Fin.last k.len)))).app (op k) (s.family k θ) :=
  ⟨InfinityCat.Monadicity.nerveMapNat α, rfl, fun _ _ _ _ ↦ HEq.rfl⟩

/-- The projection takes a simplex to its chain. -/
theorem proj_app_eq_chain (n : SimplexCategory) (s : RelativeNerveSimplex F n) :
    (relativeNerve.proj F).app (op n) s = s.chain := rfl

/-- Over the one-object category an `n`-simplex is an `n`-simplex of the only value. -/
theorem bijective_over_point (G : Discrete PUnit.{u + 1} ⥤ SSet.{u}) (n : SimplexCategory) :
    Function.Bijective (α := RelativeNerveSimplex G n)
        (β := (G.obj ⟨PUnit.unit⟩).obj (op n)) fun s ↦ s.family n (𝟙 n) := by
  have hmap : ∀ {a b : Discrete PUnit.{u + 1}} (f : a ⟶ b) (k : SimplexCategoryᵒᵖ)
      (y : (G.obj a).obj k), (G.map f).app k y ≍ y := by
    intro a b f k y
    obtain rfl : a = b := Subsingleton.elim _ _
    rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]
    rfl
  refine ⟨?_, fun x ↦ ⟨⟨(Functor.const _).obj ⟨PUnit.unit⟩,
    fun k θ ↦ (G.obj ⟨PUnit.unit⟩).map θ.op x,
    fun k l ψ θ ↦ (eq_of_heq (hmap _ _ _)).trans ((G.obj _).map_comp_apply _ _ _)⟩,
    (G.obj _).map_id_apply _ _⟩⟩
  intro s t h
  have key : ∀ (r : RelativeNerveSimplex G n) (k : SimplexCategory) (θ : k ⟶ n),
      r.family k θ ≍ (G.obj ⟨PUnit.unit⟩).map θ.op (r.family n (𝟙 n)) := fun r k θ ↦
    (congr_arg_heq (r.family k) (Category.comp_id θ)).symm.trans
      ((hmap _ _ _).symm.trans (heq_of_eq (r.compat n k θ (𝟙 n))))
  obtain ⟨c, g, hg⟩ := s
  obtain ⟨c', g', hg'⟩ := t
  obtain rfl : c = c' :=
    CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) fun _ _ _ ↦ Subsingleton.elim _ _
  refine RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k ↦ funext fun θ ↦ eq_of_heq ?_))
  exact (key ⟨c, g, hg⟩ k θ).trans ((heq_of_eq (congrArg _ h)).trans (key ⟨c, g', hg'⟩ k θ).symm)

/-- For the constant diagram at `K` a simplex is a chain and a simplex of `K`. -/
theorem bijective_prodMk_of_constant (K : SSet.{u}) (n : SimplexCategory) :
    Function.Bijective (α := RelativeNerveSimplex ((Functor.const I).obj K) n)
      (β := ComposableArrows I n.len × K.obj (op n)) fun s ↦ (s.chain, s.family n (𝟙 n)) := by
  have key : ∀ (s : RelativeNerveSimplex ((Functor.const I).obj K) n) (k : SimplexCategory)
      (θ : k ⟶ n), s.family k θ = K.map θ.op (s.family n (𝟙 n)) := fun s k θ ↦ by
    have h : s.family k (θ ≫ 𝟙 n) = K.map θ.op (s.family n (𝟙 n)) := s.compat n k θ (𝟙 n)
    rwa [Category.comp_id] at h
  refine ⟨fun s t h ↦ ?_, fun ⟨c, x⟩ ↦
    ⟨⟨c, fun k θ ↦ K.map θ.op x, fun k l ψ θ ↦ K.map_comp_apply θ.op ψ.op x⟩,
      Prod.ext rfl (K.map_id_apply (op n) x)⟩⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  refine RelativeNerveSimplex.ext h₁ (heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_))
  exact (key s k θ).trans ((congrArg (fun y ↦ K.map θ.op y) h₂).trans (key t k θ).symm)

/-- For the constant diagram at `K` the component at the whole simplex is natural: the restriction
of a simplex along `φ` has the restriction in `K` as its component. -/
theorem snd_map_of_constant (K : SSet.{u}) {m n : SimplexCategory} (φ : m ⟶ n)
    (s : RelativeNerveSimplex ((Functor.const I).obj K) n) :
    (show RelativeNerveSimplex ((Functor.const I).obj K) m from
      (relativeNerve ((Functor.const I).obj K)).map φ.op s).family m (𝟙 m) =
      K.map φ.op (s.family n (𝟙 n)) := by
  show s.family m (𝟙 m ≫ φ) = _
  have h : s.family m (φ ≫ 𝟙 n) = K.map φ.op (s.family n (𝟙 n)) := s.compat n m φ (𝟙 n)
  rw [Category.comp_id] at h
  rw [Category.id_comp]
  exact h

end Export.RelativeNerveSanity
