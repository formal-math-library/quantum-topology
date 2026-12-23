import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Pairs of arrows over a common arrow

In the levelwise homotopy fibre product of two maps `f : A ⟶ C` and `g : B ⟶ C` of simplicial
spaces, two arrows of the homotopy categories of `A` and of `B` with the same image in that of
`C` are the two projections of one arrow, between the pairs of their ends with constant paths.
An edge between the two images gives a path of arrows, and exchanging the two coordinates of
its path of paths gives the two paths of objects.

## Main results

* `HigherCat.HoArrow.exists_arrow_over`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The projection of a levelwise homotopy fibre product of diagrams to its second factor. -/
noncomputable def hoPullbackFunctor.snd {J : Type*} [Category J] {F G H : J ⥤ SSet.{u}}
    (f : F ⟶ H) (g : G ⟶ H) : hoPullbackFunctor f g ⟶ G where
  app j := hoPullback.snd (f.app j) (g.app j)
  naturality _ _ φ := hoPullback.map_snd _ _ _ (f.naturality φ).symm (g.naturality φ).symm

variable {A B C : SimplicialObject SSet.{u}} (f : A ⟶ C) (g : B ⟶ C)

/-- The point of level `0` of the homotopy fibre product given by two points with the same
image and the constant path. -/
noncomputable def hoPullbackFunctor.pairPoint {x : (A _⦋0⦌) _⦋0⦌} {x' : (B _⦋0⦌) _⦋0⦌}
    (h : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x = (g.app (op ⦋0⦌)).app (op ⦋0⦌) x') :
    ((hoPullbackFunctor f g) _⦋0⦌) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := SSet.const x) (b := SSet.const x')
    (f := f.app (op ⦋0⦌)) (g := g.app (op ⦋0⦌))
    (by rw [SSet.const_comp, SSet.const_comp, h]))

/-- The image of the point of an arrow with paths is the point of the image arrow with the
image paths. -/
theorem mapSpace.pathPoint_map {x y : (A _⦋0⦌) _⦋0⦌} (a : (A _⦋1⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ A _⦋0⦌) (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource A a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget A a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) :
    mapSpace.pathPoint A a p q hp₀ hp₁ hq₀ hq₁ ≫ mapSpace.map f x y =
      mapSpace.pathPoint C ((f.app (op ⦋1⦌)).app (op ⦋0⦌) a)
        (p ≫ f.app (op ⦋0⦌)) (q ≫ f.app (op ⦋0⦌))
        (by rw [reassoc_of% hp₀, SSet.const_comp, edgeSource_map])
        (by rw [reassoc_of% hp₁, SSet.const_comp])
        (by rw [reassoc_of% hq₀, SSet.const_comp, edgeTarget_map])
        (by rw [reassoc_of% hq₁, SSet.const_comp]) := by
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ (SSet.const_comp _ _) (Category.comp_id _) ?_)
  rw [pathSpace.ofHom_map]
  congr 1


/-- The point of an arrow with paths depends only on the arrow and the two paths. -/
theorem mapSpace.pathPoint_ext {X : SimplicialObject SSet.{u}} {x y : (X _⦋0⦌) _⦋0⦌}
    {a a' : (X _⦋1⦌) _⦋0⦌} (ha : a = a') {p p' q q' : Δ[1] ⟶ X _⦋0⦌} (hp : p = p') (hq : q = q')
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y)
    (hp₀' : intervalVertex 0 ≫ p' = SSet.const (edgeSource X a'))
    (hp₁' : intervalVertex 1 ≫ p' = SSet.const x)
    (hq₀' : intervalVertex 0 ≫ q' = SSet.const (edgeTarget X a'))
    (hq₁' : intervalVertex 1 ≫ q' = SSet.const y) :
    mapSpace.pathPoint X a p q hp₀ hp₁ hq₀ hq₁ =
      mapSpace.pathPoint X a' p' q' hp₀' hp₁' hq₀' hq₁' := by
  subst ha hp hq
  rfl

/-- The path along a map from the interval determines the map. -/
theorem pathSpace.ofHom_injective {Z : SSet.{u}} :
    Function.Injective (pathSpace.ofHom : (Δ[1] ⟶ Z) → (Δ[0] ⟶ pathSpace Z)) := by
  intro γ γ' h
  have h' := congrArg (fun k => lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    MonoidalClosed.uncurry k) h
  simpa [pathSpace.ofHom] using h'

/-- Constant maps from the point with the same value have the same vertex. -/
theorem eq_of_const_eq {K : SSet.{u}} {a b : K _⦋0⦌}
    (h : (SSet.const a : Δ[0] ⟶ K) = SSet.const b) : a = b :=
  (SSet.yonedaEquiv_const a).symm.trans
    ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const b))

/-- The path component of a pair of points with the same image is the constant path. -/
theorem pathSpace.const_path_eq {x : (A _⦋0⦌) _⦋0⦌} {z : (C _⦋0⦌) _⦋0⦌}
    (h : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x = z) :
    (SSet.const x : Δ[0] ⟶ A _⦋0⦌) ≫ f.app (op ⦋0⦌) ≫ pathSpace.const (C _⦋0⦌) =
      pathSpace.ofHom (SSet.const z) := by
  rw [← pathSpace.const_comp_const, ← h, ← SSet.const_comp, Category.assoc]

/-- Two paths and a path of paths between their images, read in the other coordinate, form a
path in the homotopy fibre product. -/
theorem hoPullback.exists_path_of_paths {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    (p : Δ[1] ⟶ X) (p' : Δ[1] ⟶ Y) (K : Δ[1] ⟶ pathSpace Z)
    (h₀ : intervalVertex 0 ≫ K = pathSpace.ofHom (p ≫ f))
    (h₁ : intervalVertex 1 ≫ K = pathSpace.ofHom (p' ≫ g)) :
    ∃ s : Δ[1] ⟶ hoPullback f g, s ≫ hoPullback.fst f g = p ∧ s ≫ hoPullback.snd f g = p' ∧
      ∀ i : Fin 2, intervalVertex i ≫ s ≫ hoPullback.path f g =
        pathSpace.ofHom (K ≫ pathSpace.ev Z i) := by
  let side : Δ[0] ⟶ pathSpace (hoPullback f g) :=
    hoPullback.mk (f := (ihom Δ[1]).map f) (g := (ihom Δ[1]).map g)
      (pathSpace.ofHom p) (pathSpace.ofHom p') (pathSpace.ofHom K)
      (by rw [pathSpace.ofHom_map, pathSpace.ofHom_ev, h₀])
      (by rw [pathSpace.ofHom_map, pathSpace.ofHom_ev, h₁]) ≫
    hoPullback.toPathSpace f g
  obtain ⟨s, hs⟩ := pathSpace.exists_ofHom_eq side
  refine ⟨s, pathSpace.ofHom_injective ?_, pathSpace.ofHom_injective ?_, fun i => ?_⟩
  · rw [← pathSpace.ofHom_map, hs, Category.assoc, hoPullback.toPathSpace_map_fst,
      hoPullback.mk_fst]
  · rw [← pathSpace.ofHom_map, hs, Category.assoc, hoPullback.toPathSpace_map_snd,
      hoPullback.mk_snd]
  · rw [← Category.assoc, ← pathSpace.ofHom_ev, hs, Category.assoc, Category.assoc,
      hoPullback.toPathSpace_ev_assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
      pathSpace.ofHom_map]

/-- A map into a homotopy fibre product through a map with known projections is determined
by the three components. -/
theorem hoPullback.hom_ext_of_components {K L X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {v : K ⟶ L} {s : L ⟶ hoPullback f g} {p : L ⟶ X} {p' : L ⟶ Y} {r : K ⟶ pathSpace Z}
    (hs : s ≫ hoPullback.fst f g = p) (hs' : s ≫ hoPullback.snd f g = p')
    (hr : v ≫ s ≫ hoPullback.path f g = r) {ψ : K ⟶ hoPullback f g}
    (h₁ : v ≫ p = ψ ≫ hoPullback.fst f g) (h₂ : v ≫ p' = ψ ≫ hoPullback.snd f g)
    (h₃ : r = ψ ≫ hoPullback.path f g) : v ≫ s = ψ :=
  hoPullback.hom_ext (by rw [Category.assoc, hs, h₁]) (by rw [Category.assoc, hs', h₂])
    (by rw [Category.assoc, hr, h₃])

section MapComponents

variable {K X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
  {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} {a : K ⟶ X} {b : K ⟶ Y} {p : K ⟶ pathSpace Z}
  {h₀ : a ≫ f = p ≫ pathSpace.ev Z 0} {h₁ : b ≫ g = p ≫ pathSpace.ev Z 1}

/-- The first component of the image of a point built from components. -/
theorem hoPullback.mk_map_fst (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    (hoPullback.mk a b p h₀ h₁ ≫ hoPullback.map α β γ hf hg) ≫ hoPullback.fst f' g' = a ≫ α := by
  simp

/-- The second component of the image of a point built from components. -/
theorem hoPullback.mk_map_snd (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    (hoPullback.mk a b p h₀ h₁ ≫ hoPullback.map α β γ hf hg) ≫ hoPullback.snd f' g' = b ≫ β := by
  simp

/-- The path component of the image of a point built from components. -/
theorem hoPullback.mk_map_path (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    (hoPullback.mk a b p h₀ h₁ ≫ hoPullback.map α β γ hf hg) ≫ hoPullback.path f' g' =
      p ≫ (ihom Δ[1]).map γ := by
  simp

end MapComponents

/-- The starts of the image paths of a family of points of a homotopy fibre product. -/
theorem hoPullback.comp_path_map_ev₀ {K X Y Z Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    (E : K ⟶ hoPullback f g) (k : Z ⟶ Z') :
    (E ≫ hoPullback.path f g ≫ (ihom Δ[1]).map k) ≫ pathSpace.ev Z' 0 =
      (E ≫ hoPullback.fst f g) ≫ f ≫ k := by
  simp only [Category.assoc, pathSpace.map_ev, hoPullback.condition₀_assoc]

/-- The ends of the image paths of a family of points of a homotopy fibre product. -/
theorem hoPullback.comp_path_map_ev₁ {K X Y Z Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    (E : K ⟶ hoPullback f g) (k : Z ⟶ Z') :
    (E ≫ hoPullback.path f g ≫ (ihom Δ[1]).map k) ≫ pathSpace.ev Z' 1 =
      (E ≫ hoPullback.snd f g) ≫ g ≫ k := by
  simp only [Category.assoc, pathSpace.map_ev, hoPullback.condition₁_assoc]

/-- The class of the image of a point of the space of arrows given by an arrow and two paths,
between any names of the images of the two end points. -/
theorem HoArrow.map_mk_pathPoint {x y : (A _⦋0⦌) _⦋0⦌} {z w : (C _⦋0⦌) _⦋0⦌}
    (hz : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x = z) (hw : (f.app (op ⦋0⦌)).app (op ⦋0⦌) y = w)
    (a : (A _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ A _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource A a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget A a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) :
    HoArrow.map f ⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv
        (mapSpace.pathPoint A a p q hp₀ hp₁ hq₀ hq₁))⟩ =
      ⟨z, w, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint C
        ((f.app (op ⦋1⦌)).app (op ⦋0⦌) a) (p ≫ f.app (op ⦋0⦌)) (q ≫ f.app (op ⦋0⦌))
        (by rw [reassoc_of% hp₀, SSet.const_comp, edgeSource_map])
        (by rw [reassoc_of% hp₁, SSet.const_comp, hz])
        (by rw [reassoc_of% hq₀, SSet.const_comp, edgeTarget_map])
        (by rw [reassoc_of% hq₁, SSet.const_comp, hw])))⟩ := by
  subst hz hw
  exact congrArg (fun c => (⟨_, _, c⟩ : HoArrow C)) ((SSet.mapπ₀_mk _ _).trans
    (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (mapSpace.pathPoint_map f a p q hp₀ hp₁ hq₀ hq₁)))))

/-- Two arrows with the same image are the projections of one arrow of the levelwise homotopy
fibre product, between the pairs of their ends. -/
theorem HoArrow.exists_arrow_over [SSet.KanComplex (C _⦋0⦌)] [SSet.KanComplex (C _⦋1⦌)]
    (α : HoArrow A) (β : HoArrow B) (h : α.map f = β.map g) :
    ∃ (hs : (f.app (op ⦋0⦌)).app (op ⦋0⦌) α.src = (g.app (op ⦋0⦌)).app (op ⦋0⦌) β.src)
      (ht : (f.app (op ⦋0⦌)).app (op ⦋0⦌) α.tgt = (g.app (op ⦋0⦌)).app (op ⦋0⦌) β.tgt)
      (γ : HoArrow (hoPullbackFunctor f g)),
      γ.src = hoPullbackFunctor.pairPoint f g hs ∧ γ.tgt = hoPullbackFunctor.pairPoint f g ht ∧
        γ.map (hoPullbackFunctor.fst f g) = α ∧ γ.map (hoPullbackFunctor.snd f g) = β := by
  obtain ⟨x, y, c⟩ := α
  obtain ⟨x', y', d⟩ := β
  have hs : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x = (g.app (op ⦋0⦌)).app (op ⦋0⦌) x' :=
    congrArg HoArrow.src h
  have ht : (f.app (op ⦋0⦌)).app (op ⦋0⦌) y = (g.app (op ⦋0⦌)).app (op ⦋0⦌) y' :=
    congrArg HoArrow.tgt h
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective d
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, hc⟩ :=
    mapSpace.exists_eq_pathPoint A (SSet.yonedaEquiv.symm c)
  obtain ⟨b, p', q', hp₀', hp₁', hq₀', hq₁', hd⟩ :=
    mapSpace.exists_eq_pathPoint B (SSet.yonedaEquiv.symm d)
  obtain rfl : c = SSet.yonedaEquiv (mapSpace.pathPoint A a p q hp₀ hp₁ hq₀ hq₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 hc
  obtain rfl : d = SSet.yonedaEquiv (mapSpace.pathPoint B b p' q' hp₀' hp₁' hq₀' hq₁') :=
    SSet.yonedaEquiv.symm_apply_eq.1 hd
  rw [HoArrow.map_mk_pathPoint f hs ht, HoArrow.map_mk_pathPoint g rfl rfl] at h
  have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  have := kanComplex_tensor (C _⦋0⦌) (C _⦋0⦌)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (mapSpace C ((g.app (op ⦋0⦌)).app (op ⦋0⦌) x')
      ((g.app (op ⦋0⦌)).app (op ⦋0⦌) y')) := kanComplex_hoPullback _ _
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h'
  let E := SSet.yonedaEquiv.symm e.edge
  have E₀ := (intervalVertex_zero_comp_edge e).trans
    ((SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  have E₁ := (intervalVertex_one_comp_edge e).trans
    ((SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  let γ := E ≫ hoPullback.fst _ _
  let K₁ := E ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (fst (C _⦋0⦌) (C _⦋0⦌))
  let K₂ := E ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (snd (C _⦋0⦌) (C _⦋0⦌))
  have hγ₀ : intervalVertex 0 ≫ γ = SSet.const ((f.app (op ⦋1⦌)).app (op ⦋0⦌) a) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ hoPullback.fst _ _) E₀).trans (hoPullback.mk_fst _ _ _ _ _))
  have hγ₁ : intervalVertex 1 ≫ γ = SSet.const ((g.app (op ⦋1⦌)).app (op ⦋0⦌) b) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ hoPullback.fst _ _) E₁).trans (hoPullback.mk_fst _ _ _ _ _))
  have hK₁₀ : intervalVertex 0 ≫ K₁ = pathSpace.ofHom (p ≫ f.app (op ⦋0⦌)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) E₀).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _))).trans ?_
    rw [pathSpace.ofHom_map, lift_fst]
  have hK₁₁ : intervalVertex 1 ≫ K₁ = pathSpace.ofHom (p' ≫ g.app (op ⦋0⦌)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) E₁).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _))).trans ?_
    rw [pathSpace.ofHom_map, lift_fst]
  have hK₂₀ : intervalVertex 0 ≫ K₂ = pathSpace.ofHom (q ≫ f.app (op ⦋0⦌)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) E₀).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _))).trans ?_
    rw [pathSpace.ofHom_map, lift_snd]
  have hK₂₁ : intervalVertex 1 ≫ K₂ = pathSpace.ofHom (q' ≫ g.app (op ⦋0⦌)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) E₁).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _))).trans ?_
    rw [pathSpace.ofHom_map, lift_snd]
  -- the two paths in the base, read in the other coordinate
  have hev₀ : K₁ ≫ pathSpace.ev _ 0 = γ ≫ C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op :=
    (hoPullback.comp_path_map_ev₀ E _).trans (congrArg (γ ≫ ·) (lift_fst _ _))
  have hev₀' : K₂ ≫ pathSpace.ev _ 0 = γ ≫ C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op :=
    (hoPullback.comp_path_map_ev₀ E _).trans (congrArg (γ ≫ ·) (lift_snd _ _))
  have hev₁ : K₁ ≫ pathSpace.ev _ 1 = SSet.const ((g.app (op ⦋0⦌)).app (op ⦋0⦌) x') :=
    (hoPullback.comp_path_map_ev₁ E _).trans
      ((congrArg (_ ≫ ·) (lift_fst _ _)).trans (SSet.comp_const _ _))
  have hev₁' : K₂ ≫ pathSpace.ev _ 1 = SSet.const ((g.app (op ⦋0⦌)).app (op ⦋0⦌) y') :=
    (hoPullback.comp_path_map_ev₁ E _).trans
      ((congrArg (_ ≫ ·) (lift_snd _ _)).trans (SSet.comp_const _ _))
  let P := hoPullbackFunctor f g
  let top : Δ[0] ⟶ P _⦋1⦌ := hoPullback.mk (SSet.const a) (SSet.const b) (pathSpace.ofHom γ)
    (by rw [pathSpace.ofHom_ev, hγ₀, SSet.const_comp])
    (by rw [pathSpace.ofHom_ev, hγ₁, SSet.const_comp])
  obtain ⟨s₁, hs₁, hs₁', es₁⟩ := hoPullback.exists_path_of_paths p p' K₁ hK₁₀ hK₁₁
  obtain ⟨s₂, hs₂, hs₂', es₂⟩ := hoPullback.exists_path_of_paths q q' K₂ hK₂₀ hK₂₁
  have e₁₀ : intervalVertex 0 ≫ s₁ = top ≫ P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
    refine hoPullback.hom_ext_of_components hs₁ hs₁' (es₁ 0) ?_ ?_ ?_
    · exact hp₀.trans ((SSet.const_comp _ _).symm.trans (hoPullback.mk_map_fst (f.naturality _).symm (g.naturality _).symm).symm)
    · exact hp₀'.trans ((SSet.const_comp _ _).symm.trans (hoPullback.mk_map_snd (f.naturality _).symm (g.naturality _).symm).symm)
    · rw [hev₀, ← pathSpace.ofHom_map]
      exact (hoPullback.mk_map_path (f.naturality _).symm (g.naturality _).symm).symm
  have e₂₀ : intervalVertex 0 ≫ s₂ = top ≫ P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    refine hoPullback.hom_ext_of_components hs₂ hs₂' (es₂ 0) ?_ ?_ ?_
    · exact hq₀.trans ((SSet.const_comp _ _).symm.trans (hoPullback.mk_map_fst (f.naturality _).symm (g.naturality _).symm).symm)
    · exact hq₀'.trans ((SSet.const_comp _ _).symm.trans (hoPullback.mk_map_snd (f.naturality _).symm (g.naturality _).symm).symm)
    · rw [hev₀', ← pathSpace.ofHom_map]
      exact (hoPullback.mk_map_path (f.naturality _).symm (g.naturality _).symm).symm
  have e₁₁ : intervalVertex 1 ≫ s₁ = SSet.const (hoPullbackFunctor.pairPoint f g hs) := by
    refine Eq.trans ?_ ((Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _))
    refine hoPullback.hom_ext_of_components hs₁ hs₁' (es₁ 1) ?_ ?_ ?_
    · exact hp₁.trans (hoPullback.lift_fst _).symm
    · exact hp₁'.trans (hoPullback.lift_snd _).symm
    · exact (congrArg pathSpace.ofHom hev₁).trans
        ((pathSpace.const_path_eq f hs).symm.trans (hoPullback.lift_path _).symm)
  have e₂₁ : intervalVertex 1 ≫ s₂ = SSet.const (hoPullbackFunctor.pairPoint f g ht) := by
    refine Eq.trans ?_ ((Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _))
    refine hoPullback.hom_ext_of_components hs₂ hs₂' (es₂ 1) ?_ ?_ ?_
    · exact hq₁.trans (hoPullback.lift_fst _).symm
    · exact hq₁'.trans (hoPullback.lift_snd _).symm
    · exact (congrArg pathSpace.ofHom hev₁').trans
        ((pathSpace.const_path_eq f ht).symm.trans (hoPullback.lift_path _).symm)
  obtain ⟨t, ht'⟩ : ∃ t, top = SSet.const t := ⟨_, eq_const_yonedaEquiv top⟩
  refine ⟨hs, ht, ⟨_, _, SSet.π₀.mk (SSet.yonedaEquiv
    (mapSpace.pathPoint P t s₁ s₂
      (e₁₀.trans ((congrArg (· ≫ _) ht').trans (SSet.const_comp _ _))) e₁₁
      (e₂₀.trans ((congrArg (· ≫ _) ht').trans (SSet.const_comp _ _))) e₂₁))⟩, rfl, rfl, ?_, ?_⟩
  · have hx : (((hoPullbackFunctor.fst f g).app (op ⦋0⦌)).app (op ⦋0⦌))
        (hoPullbackFunctor.pairPoint f g hs) = x :=
      (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))
    have hy : (((hoPullbackFunctor.fst f g).app (op ⦋0⦌)).app (op ⦋0⦌))
        (hoPullbackFunctor.pairPoint f g ht) = y :=
      (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))
    refine (HoArrow.map_mk_pathPoint (hoPullbackFunctor.fst f g) hx hy t s₁ s₂ _ _ _ _).trans ?_
    refine congrArg (fun k => (⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv k)⟩ : HoArrow A)) ?_
    exact mapSpace.pathPoint_ext (eq_of_const_eq ((SSet.const_comp _ _).symm.trans
      ((congrArg (· ≫ _) ht'.symm).trans (hoPullback.mk_fst _ _ _ _ _)))) hs₁ hs₂ _ _ _ _ _ _ _ _
  · have hx : (((hoPullbackFunctor.snd f g).app (op ⦋0⦌)).app (op ⦋0⦌))
        (hoPullbackFunctor.pairPoint f g hs) = x' :=
      (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        (hoPullback.lift_snd _)).trans (SSet.yonedaEquiv_const _))
    have hy : (((hoPullbackFunctor.snd f g).app (op ⦋0⦌)).app (op ⦋0⦌))
        (hoPullbackFunctor.pairPoint f g ht) = y' :=
      (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        (hoPullback.lift_snd _)).trans (SSet.yonedaEquiv_const _))
    refine (HoArrow.map_mk_pathPoint (hoPullbackFunctor.snd f g) hx hy t s₁ s₂ _ _ _ _).trans ?_
    refine congrArg (fun k => (⟨x', y', SSet.π₀.mk (SSet.yonedaEquiv k)⟩ : HoArrow B)) ?_
    exact mapSpace.pathPoint_ext (eq_of_const_eq ((SSet.const_comp _ _).symm.trans
      ((congrArg (· ≫ _) ht'.symm).trans (hoPullback.mk_snd _ _ _ _ _)))) hs₁' hs₂' _ _ _ _ _ _ _ _

end HigherCat
