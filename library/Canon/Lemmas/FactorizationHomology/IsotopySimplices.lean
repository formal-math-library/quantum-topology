/-
The 1- and 2-morphisms of the oriented disks between planes.
-/
import Canon.FactorizationHomology.DiskCells
import Canon.Lemmas.Checks.FactorizationHomology.Discs

/-!
# The embeddings and the isotopies are the 1- and 2-morphisms between planes

Ben-Zvi, Brochier and Jordan, *Integrating quantum groups over surfaces*, Section 2.1, describe
the 1-morphisms of the ∞-category of oriented disks as the embeddings and the 2-morphisms as the
paths between embeddings, that is, the isotopies.  This file proves it for the simplices of the
library: an edge between planes comes from exactly one embedding, and a 2-simplex whose first two
edges are embeddings of planes comes from exactly one isotopy.

## Main results

* `InfinityCat.OperadicNerve.exists_triangle_eq`: a 2-simplex of an operadic nerve with edges `f`
  and `g` is the triangle of `f`, `g` and a path in the space of morphisms.
* `InfinityCat.OperadicNerve.triangle_eq_triangle_iff`: the triangle determines this path.
* `FactorizationHomology.Disk2Op.existsUnique_embeddingEdge_eq`: an edge of the oriented disks
  between planes is the edge of exactly one embedding.
* `FactorizationHomology.Disk2Op.existsUnique_isotopySimplex_eq`: a 2-simplex of the oriented
  disks between planes is the simplex of exactly one isotopy.
-/

universe u

open CategoryTheory Simplicial Opposite Topology

namespace InfinityCat.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The edge of a path of morphisms of families, as a map from the unit interval. -/
theorem Fam.toSSetObj₁Equiv_pathEdge {X Y : Fam U hC} {f g : X ⟶ Y} (γ : Path f g) :
    TopCat.toSSetObj₁Equiv (X := TopCat.of (X ⟶ Y)) (Fam.pathEdge γ) =
      (TopCat.pathEquiv.symm γ).hom :=
  Equiv.apply_symm_apply _ _

/-- An edge of the space of morphisms between two families is the edge of a path. -/
theorem Fam.exists_pathEdge_eq {X Y : Fam U hC} {g : X ⟶ Y}
    (e : (SimplicialCategory.sHom X Y) _⦋1⦌)
    (he : (SimplicialCategory.sHom X Y).δ 0 e = SimplicialCategory.homEquiv' X Y g) :
    ∃ (f : X ⟶ Y) (γ : Path f g), Fam.pathEdge γ = e := by
  rw [Fam.homEquiv'_eq] at he
  let c : TopCat.I ⟶ TopCat.of (X ⟶ Y) := TopCat.toSSetObj₁Equiv e
  have h1 : c 1 = g := (TopCat.toSSetObj₁Equiv_apply_one _).trans
    ((congrArg (TopCat.toSSetObj₀Equiv (X := TopCat.of (X ⟶ Y))) he).trans
      (Equiv.apply_symm_apply _ _))
  let p : (TopCat.of (X ⟶ Y)).Path (c 0) g := ⟨c, rfl, h1⟩
  refine ⟨c 0, TopCat.pathEquiv p, ?_⟩
  apply TopCat.toSSetObj₁Equiv.injective
  rw [Fam.toSSetObj₁Equiv_pathEdge, Equiv.symm_apply_apply]

/-- The triangles of two morphisms and of two paths that end at their composite are equal exactly
when the paths take the same values. -/
theorem triangle_eq_triangle_iff {X Y Z : Fam U hC} (f : X ⟶ Y) (g : Y ⟶ Z) {h h' : X ⟶ Z}
    (γ : Path h (f ≫ g)) (γ' : Path h' (f ≫ g)) :
    triangle f g γ = triangle f g γ' ↔ ∀ t, γ t = γ' t := by
  constructor
  · intro e t
    have h1 := congrArg (TopCat.toSSetObj₁Equiv (X := TopCat.of (X ⟶ Z)))
      (CoherentNerve.triangle_injective f g (Fam.δ_zero_pathEdge γ) (Fam.δ_zero_pathEdge γ') e)
    rw [Fam.toSSetObj₁Equiv_pathEdge, Fam.toSSetObj₁Equiv_pathEdge] at h1
    exact congrArg (fun c : TopCat.I ⟶ TopCat.of (X ⟶ Z) => c (ULift.up t)) h1
  · intro e
    obtain rfl : h = h' := γ.source.symm.trans ((e 0).trans γ'.source)
    obtain rfl : γ = γ' := Path.ext (funext e)
    rfl

/-- A 2-simplex of an operadic nerve whose edges from the vertex `0` to `1` and from `1` to `2` are
those of the morphisms `f` and `g` is the triangle of `f`, `g` and a path that ends at their
composite. -/
theorem exists_triangle_eq {X Y Z : Fam U hC} (f : X ⟶ Y) (g : Y ⟶ Z)
    (σ : (OperadicNerve U hC) _⦋2⦌) (h₂ : (OperadicNerve U hC).δ 2 σ = edge f)
    (h₀ : (OperadicNerve U hC).δ 0 σ = edge g) :
    ∃ (h : X ⟶ Z) (γ : Path h (f ≫ g)), triangle f g γ = σ := by
  have key : ∀ {X' Y' Z' : Fam U hC} (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
      (e : (SimplicialCategory.sHom X' Z') _⦋1⦌)
      (he : (SimplicialCategory.sHom X' Z').δ 0 e = SimplicialCategory.homEquiv' X' Z' (f' ≫ g')),
      ComposableArrows.mk₁ f' = ComposableArrows.mk₁ f →
      ComposableArrows.mk₁ g' = ComposableArrows.mk₁ g →
      ∃ (h : X ⟶ Z) (γ : Path h (f ≫ g)), triangle f g γ = CoherentNerve.triangle f' g' e he := by
    intro X' Y' Z' f' g' e he hf hg
    have hX : X' = X := congrArg (fun F : ComposableArrows (Fam U hC) 1 => F.obj 0) hf
    have hY : Y' = Y := congrArg (fun F : ComposableArrows (Fam U hC) 1 => F.obj 1) hf
    have hZ : Z' = Z := congrArg (fun F : ComposableArrows (Fam U hC) 1 => F.obj 1) hg
    subst hX hY hZ
    obtain rfl : f' = f := CoherentNerve.hom_eq_of_sigma_mk_eq (congrArg
      (fun F : ComposableArrows (Fam U hC) 1 =>
        (⟨F.obj 0, F.obj 1, F.map (homOfLE (Fin.zero_le (1 : Fin 2)))⟩ :
          Σ A B : Fam U hC, A ⟶ B)) hf)
    obtain rfl : g' = g := CoherentNerve.hom_eq_of_sigma_mk_eq (congrArg
      (fun F : ComposableArrows (Fam U hC) 1 =>
        (⟨F.obj 0, F.obj 1, F.map (homOfLE (Fin.zero_le (1 : Fin 2)))⟩ :
          Σ A B : Fam U hC, A ⟶ B)) hg)
    obtain ⟨h, γ, rfl⟩ := Fam.exists_pathEdge_eq e he
    exact ⟨h, γ, rfl⟩
  have hσ := CoherentNerve.eq_triangle σ
  obtain ⟨h, γ, e⟩ := key (CoherentNerve.edge₀₁ σ) (CoherentNerve.edge₁₂ σ)
    (CoherentNerve.twoCell σ) (CoherentNerve.δ_zero_twoCell σ)
    (CoherentNerve.ofNerve_app_injective (Fam U hC) (op ⦋1⦌)
      ((CoherentNerve.δ_two_triangle _ _ _ _).symm.trans
        ((congrArg ((OperadicNerve U hC).δ 2) hσ.symm).trans h₂)))
    (CoherentNerve.ofNerve_app_injective (Fam U hC) (op ⦋1⦌)
      ((CoherentNerve.δ_zero_triangle _ _ _ _).symm.trans
        ((congrArg ((OperadicNerve U hC).δ 0) hσ.symm).trans h₀)))
  exact ⟨h, γ, e.trans hσ.symm⟩

end InfinityCat.OperadicNerve

namespace FactorizationHomology.Disk2Op

open InfinityCat InfinityCat.OperadicNerve

variable {l m n : ℕ}

/-- **The 1-morphisms between planes are the embeddings.**  An edge of the ∞-category of oriented
disks from `m` planes to `n` planes that discards no plane is the edge of exactly one embedding
of planes. -/
theorem existsUnique_embeddingEdge_eq (e : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋1⦌)
    (h₁ : ((Disk2Op.{u} false false : SSet.{u + 1}).δ 1 e).1 = vertex (planes.{u} m))
    (h₀ : ((Disk2Op.{u} false false : SSet.{u + 1}).δ 0 e).1 = vertex (planes.{u} n))
    (he : ∀ F : planes.{u} m ⟶ planes.{u} n, edge F = e → ∀ i, (Fam.Hom.index F i).isSome) :
    ∃! f : PlanesEmbedding m n, embeddingEdge f = e := by
  obtain ⟨X, Y, F, hF⟩ := OperadicNerve.exists_edge_eq e.1
  obtain rfl : X = planes m := vertex_injective
    ((δ_one_edge F).symm.trans ((congrArg _ hF.symm).trans h₁))
  obtain rfl : Y = planes n := vertex_injective
    ((δ_zero_edge F).symm.trans ((congrArg _ hF.symm).trans h₀))
  obtain ⟨f, hf, hu⟩ := Checks.Discs.existsUnique_toHom_eq F (he F (Subtype.ext hF.symm))
  exact ⟨f, Subtype.ext ((congrArg OperadicNerve.edge hf).trans hF.symm), fun g hg =>
    hu g (edge_injective ((congrArg Subtype.val hg).trans hF))⟩

/-- The maps of `ℝ²` of a path of embeddings of planes with constant index map depend continuously
on the time and the point. -/
theorem PlanesEmbedding.continuous_map_of_toHom {T : Type*} [TopologicalSpace T]
    (H : T → PlanesEmbedding m n) {α : Fin m → Fin n} (hα : ∀ t, (H t).index = α)
    (hH : Continuous fun t => (H t).toHom.{u}) (i : Fin m) :
    Continuous fun q : T × EuclideanSpace ℝ (Fin 2) => (H q.1).map i q.2 := by
  let φ : T → (Surface.plane.{u} false ⟶ Surface.plane.{u} false) := fun t =>
    Surface.planeHom ((H t).map i) ((H t).smooth i) ((H t).injective_map i) ((H t).det_pos i)
  have h1 : Continuous φ := by
    have h2 : Continuous fun t => (Sum.inr ⟨α i, φ t⟩ :
        Fam.Component (planes.{u} m) (planes.{u} n) i) := by
      have h3 := (continuous_apply i).comp (continuous_subtype_val.comp hH)
      refine h3.congr fun t => ?_
      rw [← hα t]
      rfl
    have h4 : IsEmbedding fun ψ : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
        (Sum.inr ⟨α i, ψ⟩ : Fam.Component (planes.{u} m) (planes.{u} n) i) :=
      IsEmbedding.inr.comp (IsEmbedding.sigmaMk (i := α i))
    exact h4.continuous_iff.2 h2
  have h2 : Continuous fun q : T × Surface.plane.{u} false =>
      Surface.Hom.toContinuousMap (φ q.1) q.2 :=
    ContinuousMap.continuous_uncurry_of_continuous ⟨_, continuous_subtype_val.comp h1⟩
  exact ModelDisk.continuous_toPlane.comp
    (h2.comp (continuous_fst.prodMk (ModelDisk.continuous_ofPlane.comp continuous_snd)))

/-- **The 2-morphisms between planes are the isotopies.**  A 2-simplex of the ∞-category of
oriented disks whose edges from the vertex `0` to `1` and from `1` to `2` are the embeddings of
planes `f` and `g` is the simplex of exactly one isotopy that ends at their composite. -/
theorem existsUnique_isotopySimplex_eq (f : PlanesEmbedding l m) (g : PlanesEmbedding m n)
    (σ : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌)
    (h₂ : (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 σ = embeddingEdge f)
    (h₀ : (Disk2Op.{u} false false : SSet.{u + 1}).δ 0 σ = embeddingEdge g) :
    ∃! H : unitInterval → PlanesEmbedding l n,
      ∃ (hindex : ∀ t, (H t).index = g.index ∘ f.index)
        (hcont : ∀ i, Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
          (H q.1).map i q.2)
        (hend : H 1 = f.comp g), isotopySimplex f g H hindex hcont hend = σ := by
  obtain ⟨h, γ, hγ⟩ := exists_triangle_eq f.toHom g.toHom σ.1 (congrArg Subtype.val h₂)
    (congrArg Subtype.val h₀)
  have hindex : ∀ (t : unitInterval) (i : Fin l),
      Fam.Hom.index (γ t) i = some (g.index (f.index i)) := fun t i => by
    have h1 := ((Fam.isLocallyConstant_hom_index _ _).comp_continuous
      γ.continuous).apply_eq_of_preconnectedSpace t 1
    exact (congrFun h1 i).trans
      (congrArg (fun F : planes.{u} l ⟶ planes.{u} n => Fam.Hom.index F i) γ.target)
  have hH : ∀ t, ∃! e : PlanesEmbedding l n, e.toHom = γ t := fun t =>
    Checks.Discs.existsUnique_toHom_eq (γ t) fun i => by
      rw [hindex t i]
      rfl
  choose H hH hHu using hH
  have hα : ∀ t, (H t).index = g.index ∘ f.index := fun t => funext fun i => by
    have h1 := hindex t i
    rw [← hH t] at h1
    exact Option.some.inj h1
  have hend : H 1 = f.comp g := (hHu 1 _ ((f.toHom_comp g).trans γ.target.symm)).symm
  have hcont := PlanesEmbedding.continuous_map_of_toHom.{u} H hα
    (γ.continuous.congr fun t => (hH t).symm)
  refine ⟨H, ⟨hα, hcont, hend, Subtype.ext (Eq.trans ?_ hγ)⟩, ?_⟩
  · exact (triangle_eq_triangle_iff _ _ (isotopyPath f g H hα hcont hend) γ).2 hH
  · rintro H' ⟨hα', hcont', hend', e⟩
    have h1 := (triangle_eq_triangle_iff _ _ (isotopyPath f g H' hα' hcont' hend') γ).1
      ((congrArg Subtype.val e).trans hγ.symm)
    exact funext fun t => hHu t _ (h1 t)

end FactorizationHomology.Disk2Op
