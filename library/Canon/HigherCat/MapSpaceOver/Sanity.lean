import Canon.HigherCat.MapSpaceOver
import Canon.HigherCat.HomotopyFiberProduct.Sanity
import Canon.Lemmas.HigherCat.DiscreteSpacePi
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.MapOverPoint

/-!
# Tests of the space of maps over a base

The points of `Map_{/X}(M, N)` are shown to be the maps `f : M ⟶ N` together with a simplicial
homotopy from `f ≫ ψ` to `φ`, by a bijection and, more coarsely, by a criterion for the space to
have a point.

The space is then computed in three cases. Over a point it is the mapping space `Map(M, N)`.
When `ψ` is an isomorphism, for instance for the maps into the base itself, it is weakly
contractible. For maps out of a point it is the homotopy fibre of `ψ`.

Over the interval `Δ[1]`, with `M` and `N` a point, the space of maps from the end `1` to the
end `0` has a point although no map commutes with the maps to the base, and the space of maps
from the end `0` to the end `1` is empty: the homotopy of a point runs from `f ≫ ψ` to `φ`.
Between two points over a discrete space there is a map over the base exactly when the points
are equal, and between two points over a contractible Kan complex there always is one. Over
the nerve of a group, the points of the space of maps from the point to the point are the
elements of the group.

In the setting of the source, where the spaces are Kan complexes, the space of maps over the
base is a Kan complex and its projection to the mapping space `Map(M, N)` is a Kan fibration.
When `ψ` is a Kan fibration, the fibre product of `Map(M, N)` and the point `φ` over
`Map(M, X)` maps to it by a weak homotopy equivalence.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

/-! ### The points -/

section Points

variable {M N X : SSet.{u}}

/-- The space of maps from `M` to `N` over `X` has a point exactly when some map `f : M ⟶ N`
has `f ≫ ψ` homotopic to `φ`. -/
theorem nonempty_point_mapSpaceOver_iff (φ : M ⟶ X) (ψ : N ⟶ X) :
    Nonempty (Δ[0] ⟶ mapSpaceOver φ ψ) ↔ ∃ f : M ⟶ N, Nonempty (SSet.Homotopy (f ≫ ψ) φ) :=
  nonempty_point_hoPullback_ihom_map_iff φ ψ

/-- The point of `Map_{/X}(M, N)` given by a map `f : M ⟶ N` and a simplicial homotopy from
`f ≫ ψ` to `φ`. -/
noncomputable def mapSpaceOver.point {φ : M ⟶ X} {ψ : N ⟶ X} (f : M ⟶ N)
    (H : SSet.Homotopy (f ≫ ψ) φ) : Δ[0] ⟶ mapSpaceOver φ ψ :=
  hoPullback.mk (ihomPoint f) (𝟙 Δ[0]) (pathSpace.ofHom (MonoidalClosed.curry H.h))
    (by
      rw [pathSpace.ofHom_ev, ihomPoint, curry_fst_comp_ihom_map]
      exact ((intervalVertex_comp_curry 0 H.h).trans
        (congrArg (fun k => MonoidalClosed.curry (fst M Δ[0] ≫ k)) H.h₀)).symm)
    (by
      rw [pathSpace.ofHom_ev, Category.id_comp, ihomPoint]
      exact ((intervalVertex_comp_curry 1 H.h).trans
        (congrArg (fun k => MonoidalClosed.curry (fst M Δ[0] ≫ k)) H.h₁)).symm)

/-- The component in `Map(M, N)` of the point given by `f` and a homotopy is the point `f`. -/
theorem mapSpaceOver.point_fst {φ : M ⟶ X} {ψ : N ⟶ X} (f : M ⟶ N)
    (H : SSet.Homotopy (f ≫ ψ) φ) :
    mapSpaceOver.point f H ≫ hoPullback.fst ((ihom M).map ψ) (ihomPoint φ) = ihomPoint f :=
  hoPullback.mk_fst _ _ _ _ _

/-- The path in `Map(M, X)` of the point given by `f` and a homotopy `H` is the path given by
the map `H.h` on the cylinder `M ⊗ Δ[1]`. -/
theorem mapSpaceOver.point_path {φ : M ⟶ X} {ψ : N ⟶ X} (f : M ⟶ N)
    (H : SSet.Homotopy (f ≫ ψ) φ) :
    mapSpaceOver.point f H ≫ hoPullback.path ((ihom M).map ψ) (ihomPoint φ) =
      pathSpace.ofHom (MonoidalClosed.curry H.h) :=
  hoPullback.mk_path _ _ _ _ _

/-- A point of `Map_{/X}(M, N)` is a map `f : M ⟶ N` together with a homotopy from `f ≫ ψ` to
`φ`: the pairs of such a map and such a homotopy correspond bijectively to the points. -/
theorem mapSpaceOver.point_bijective (φ : M ⟶ X) (ψ : N ⟶ X) :
    Function.Bijective fun p : (f : M ⟶ N) × SSet.Homotopy (f ≫ ψ) φ =>
      (mapSpaceOver.point p.1 p.2 : Δ[0] ⟶ mapSpaceOver φ ψ) := by
  constructor
  · rintro ⟨f, H⟩ ⟨f', H'⟩ h
    replace h : mapSpaceOver.point f H = mapSpaceOver.point f' H' := h
    have h₁ : ihomPoint f = ihomPoint f' := by
      rw [← mapSpaceOver.point_fst f H, ← mapSpaceOver.point_fst f' H', h]
    obtain rfl : f = f' := curry_fst_comp_injective h₁
    have h₂ : pathSpace.ofHom (MonoidalClosed.curry H.h) =
        pathSpace.ofHom (MonoidalClosed.curry H'.h) := by
      rw [← mapSpaceOver.point_path f H, ← mapSpaceOver.point_path f H', h]
    have h₃ : H.h = H'.h := MonoidalClosed.curry_injective (pathSpace.ofHom_injective h₂)
    have : H = H' := SSet.RelativeMorphism.Homotopy.ext h₃
    rw [this]
  · intro p
    change Δ[0] ⟶ hoPullback ((ihom M).map ψ) (ihomPoint φ) at p
    obtain ⟨f, hf⟩ := exists_curry_fst_comp_eq
      (p ≫ hoPullback.fst ((ihom M).map ψ) (ihomPoint φ))
    obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq
      (p ≫ hoPullback.path ((ihom M).map ψ) (ihomPoint φ))
    have e₀ : intervalVertex 0 ≫ γ = MonoidalClosed.curry (fst M Δ[0] ≫ f ≫ ψ) :=
      calc intervalVertex 0 ≫ γ = pathSpace.ofHom γ ≫ pathSpace.ev _ 0 :=
            (pathSpace.ofHom_ev γ 0).symm
        _ = p ≫ hoPullback.path _ _ ≫ pathSpace.ev _ 0 := by rw [hγ, Category.assoc]
        _ = (p ≫ hoPullback.fst _ _) ≫ (ihom M).map ψ := by
            rw [← hoPullback.condition₀, Category.assoc]
        _ = MonoidalClosed.curry (fst M Δ[0] ≫ f ≫ ψ) := by
            rw [← hf, curry_fst_comp_ihom_map]
    have e₁ : intervalVertex 1 ≫ γ = MonoidalClosed.curry (fst M Δ[0] ≫ φ) :=
      calc intervalVertex 1 ≫ γ = pathSpace.ofHom γ ≫ pathSpace.ev _ 1 :=
            (pathSpace.ofHom_ev γ 1).symm
        _ = p ≫ hoPullback.path _ _ ≫ pathSpace.ev _ 1 := by rw [hγ, Category.assoc]
        _ = (p ≫ hoPullback.snd _ _) ≫ ihomPoint φ := by
            rw [← hoPullback.condition₁, Category.assoc]
        _ = MonoidalClosed.curry (fst M Δ[0] ≫ φ) := by
            rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (p ≫ hoPullback.snd _ _) (𝟙 _),
              Category.id_comp, ihomPoint]
    have h₀ : SSet.ι₀ ≫ MonoidalClosed.uncurry γ = f ≫ ψ :=
      curry_fst_comp_injective (((intervalVertex_comp_curry 0 (MonoidalClosed.uncurry γ)).symm.trans
        (by rw [MonoidalClosed.curry_uncurry])).trans e₀)
    have h₁ : SSet.ι₁ ≫ MonoidalClosed.uncurry γ = φ :=
      curry_fst_comp_injective (((intervalVertex_comp_curry 1 (MonoidalClosed.uncurry γ)).symm.trans
        (by rw [MonoidalClosed.curry_uncurry])).trans e₁)
    refine ⟨⟨f, homotopyOfEnds (MonoidalClosed.uncurry γ) h₀ h₁⟩, ?_⟩
    change mapSpaceOver.point f (homotopyOfEnds (MonoidalClosed.uncurry γ) h₀ h₁) = p
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · exact (mapSpaceOver.point_fst f _).trans hf
    · refine (mapSpaceOver.point_path f _).trans ?_
      change pathSpace.ofHom (MonoidalClosed.curry (MonoidalClosed.uncurry γ)) = _
      rw [MonoidalClosed.curry_uncurry, hγ]

/-- The identity of `M` is a point of the space of maps from `M` to itself over `X`. -/
theorem nonempty_point_mapSpaceOver_self (φ : M ⟶ X) : Nonempty (Δ[0] ⟶ mapSpaceOver φ φ) :=
  (nonempty_point_mapSpaceOver_iff φ φ).2
    ⟨𝟙 M, ⟨homotopyOfEnds (fst M Δ[1] ≫ φ) (by rw [Category.id_comp]; rfl) rfl⟩⟩

end Points

/-! ### Three computations -/

section Values

variable {M N X : SSet.{u}}

/-- Over a point, the space of maps from `M` to `N` is the mapping space `Map(M, N)`: the
projection to it is a weak homotopy equivalence. -/
theorem isWeakEquivalence_fst_mapSpaceOver_point (φ : M ⟶ Δ[0]) (ψ : N ⟶ Δ[0]) :
    IsWeakEquivalence (hoPullback.fst ((ihom M).map ψ) (ihomPoint φ)) := by
  have : IsIso (ihomPoint φ) := isIso_curry_fst_comp_of_isTerminal SSet.stdSimplex.isTerminalObj₀ φ
  exact isWeakEquivalence_hoPullback_fst_of_isIso _ _

/-- When `ψ : N ⟶ X` is an isomorphism, for instance the identity of the base, the space of
maps from `M` to `N` over `X` is weakly contractible: up to homotopy, `φ` has exactly one lift
through `ψ`. -/
theorem isWeakEquivalence_snd_mapSpaceOver_of_isIso (φ : M ⟶ X) (ψ : N ⟶ X) [IsIso ψ] :
    IsWeakEquivalence (hoPullback.snd ((ihom M).map ψ) (ihomPoint φ)) :=
  isWeakEquivalence_hoPullback_snd_of_isIso _ _

/-- The space of maps from a point to `N` over `X` is the homotopy fibre of `ψ : N ⟶ X` over
the image of the point. -/
theorem nonempty_iso_hoFiber_mapSpaceOver (ψ : N ⟶ X) (x : X _⦋0⦌) :
    Nonempty (hoFiber ψ x ≅ mapSpaceOver (SSet.const x : Δ[0] ⟶ X) ψ) :=
  nonempty_iso_hoPullback_ihom_map_point ψ x

end Values

/-! ### Maps of points over the interval -/

section Interval

/-- Over the interval, the space of maps from the end `1` to the end `0` has a point, given by
the edge from `0` to `1`. -/
theorem nonempty_point_mapSpaceOver_interval :
    Nonempty ((Δ[0] : SSet.{u}) ⟶
      mapSpaceOver (intervalVertex 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (intervalVertex 0)) := by
  rw [nonempty_point_mapSpaceOver_iff]
  refine ⟨𝟙 _, ?_⟩
  rw [Category.id_comp, nonempty_homotopy_const_iff_nonempty_edge, stdSimplex_nonempty_edge_iff]
  decide

/-- The point of the space of maps from the end `1` to the end `0` of the interval is not a
map over the interval: the two ends are different points. -/
theorem comp_intervalVertex_zero_ne_intervalVertex_one (f : (Δ[0] : SSet.{u}) ⟶ Δ[0]) :
    f ≫ intervalVertex 0 ≠ (intervalVertex 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  comp_intervalVertex_zero_ne f

/-- Over the interval, the space of maps from the end `0` to the end `1` is empty: no edge
runs from `1` to `0`. -/
theorem isEmpty_point_mapSpaceOver_interval :
    IsEmpty ((Δ[0] : SSet.{u}) ⟶
      mapSpaceOver (intervalVertex 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (intervalVertex 1)) := by
  rw [← not_nonempty_iff, nonempty_point_mapSpaceOver_iff]
  rintro ⟨f, hf⟩
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext f (𝟙 _), Category.id_comp,
    nonempty_homotopy_const_iff_nonempty_edge, stdSimplex_nonempty_edge_iff] at hf
  exact absurd hf (by decide)

end Interval

/-! ### Maps of points over a discrete and over a contractible space -/

section Spaces

/-- Over a discrete space `S`, the space of maps from the point `s` to the point `t` has a
point exactly when `s = t`. -/
theorem nonempty_point_mapSpaceOver_discrete_iff (S : Type u) (s t : S) :
    Nonempty ((Δ[0] : SSet.{u}) ⟶ mapSpaceOver
      (SSet.const (X := Δ[0]) (Y := discrete.obj S) s) (SSet.const (X := Δ[0]) t)) ↔ s = t := by
  rw [nonempty_point_mapSpaceOver_iff]
  constructor
  · rintro ⟨f, hf⟩
    rw [SSet.comp_const, nonempty_homotopy_const_iff_nonempty_edge] at hf
    obtain ⟨e⟩ := hf
    exact (discrete_app_edge (𝟙 (discrete.obj S)) e).symm
  · rintro rfl
    exact ⟨𝟙 _, by
      rw [Category.id_comp, nonempty_homotopy_const_iff_nonempty_edge]
      exact ⟨SSet.Edge.id _⟩⟩

/-- Over the nerve of a codiscrete category, a contractible Kan complex, the space of maps from
any point to any point has a point, whether the two points are equal or not. -/
theorem nonempty_point_mapSpaceOver_codiscrete (T : Type u)
    (a b : (nerve (Codiscrete T)) _⦋0⦌) :
    Nonempty ((Δ[0] : SSet.{u}) ⟶ mapSpaceOver
      (SSet.const (X := Δ[0]) a) (SSet.const (X := Δ[0]) b)) := by
  rw [nonempty_point_mapSpaceOver_iff]
  refine ⟨𝟙 _, ?_⟩
  rw [Category.id_comp, nonempty_homotopy_const_iff_nonempty_edge]
  obtain ⟨u⟩ := nonempty_unique_edge_nerve_codiscrete T b a
  exact ⟨u.default⟩

end Spaces

/-! ### Maps of points over the nerve of a group -/

section Group

variable {G : Type u} [Group G]

/-- The homotopy between two maps from the point to the nerve of a group `G` that is given
by an element `g` of `G`: the nerve has one vertex, and the elements of `G` are its loops. -/
noncomputable def GroupNerve.loopHomotopy (c c' : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj G))
    (g : G) : SSet.Homotopy (𝟙 Δ[0] ≫ c') c :=
  homotopyOfEnds (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g))
    (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _)

/-- Over the nerve of a group `G`, the points of the space of maps from the point to the point
are the elements of `G`: each is the one map of points together with the homotopy of an
element, and different elements give different points. -/
theorem mapSpaceOver.point_loopHomotopy_bijective
    (c c' : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj G)) :
    Function.Bijective fun g : G =>
      (mapSpaceOver.point (𝟙 Δ[0]) (GroupNerve.loopHomotopy c c' g) :
        Δ[0] ⟶ mapSpaceOver c c') := by
  have hsl : snd (Δ[0] : SSet.{u}) Δ[1] ≫ lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (𝟙 Δ[1]) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
  have hls : lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 Δ[1]) ≫
      snd Δ[0] Δ[1] = 𝟙 _ := lift_snd _ _
  constructor
  · intro g g' h
    have h₁ := (mapSpaceOver.point_bijective c c').1
      (a₁ := ⟨𝟙 Δ[0], GroupNerve.loopHomotopy c c' g⟩)
      (a₂ := ⟨𝟙 Δ[0], GroupNerve.loopHomotopy c c' g'⟩) h
    have h₂ : (GroupNerve.loopHomotopy c c' g).h = (GroupNerve.loopHomotopy c c' g').h :=
      congrArg (fun H : SSet.Homotopy (𝟙 Δ[0] ≫ c') c => H.h) (eq_of_heq (Sigma.mk.inj h₁).2)
    have h₃ := congrArg (fun k => lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
      (𝟙 Δ[1]) ≫ k) h₂
    change lift _ _ ≫ snd Δ[0] Δ[1] ≫ _ = lift _ _ ≫ snd Δ[0] Δ[1] ≫ _ at h₃
    rw [reassoc_of% hls, reassoc_of% hls] at h₃
    have h₄ := congrArg GroupNerve.elt (SSet.yonedaEquiv.symm.injective h₃)
    rwa [GroupNerve.elt_mk₁, GroupNerve.elt_mk₁] at h₄
  · intro p
    obtain ⟨⟨f, H⟩, rfl⟩ := (mapSpaceOver.point_bijective c c').2 p
    obtain rfl : f = 𝟙 Δ[0] := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    refine ⟨GroupNerve.elt (SSet.yonedaEquiv
      (lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫ H.h)), ?_⟩
    have hH : GroupNerve.loopHomotopy c c' (GroupNerve.elt (SSet.yonedaEquiv
        (lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫ H.h))) = H := by
      refine SSet.RelativeMorphism.Homotopy.ext ?_
      change snd Δ[0] Δ[1] ≫ _ = H.h
      rw [← GroupNerve.hom_interval_eq, reassoc_of% hsl]
    change mapSpaceOver.point (𝟙 Δ[0]) (GroupNerve.loopHomotopy c c' _) = _
    rw [hH]

end Group

/-! ### Kan complexes -/

section Kan

variable {M N X : SSet.{u}}

/-- In the setting of the source, where the spaces `N` and `X` are Kan complexes, the space of
maps from `M` to `N` over `X` is a Kan complex, whatever `M` is. -/
theorem kanComplex_mapSpaceOver [SSet.KanComplex N] [SSet.KanComplex X] (φ : M ⟶ X)
    (ψ : N ⟶ X) : SSet.KanComplex (mapSpaceOver φ ψ) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback _ _

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- When the base `X` is a Kan complex, the projection from the space of maps from `M` to `N`
over `X` to the mapping space `Map(M, N)` is a Kan fibration: the space of maps over the base
is the homotopy fibre of post-composition with `ψ`, and not only a fibre of it. -/
theorem fibration_fst_mapSpaceOver [SSet.KanComplex X] (φ : M ⟶ X) (ψ : N ⟶ X) :
    Fibration (hoPullback.fst ((ihom M).map ψ) (ihomPoint φ)) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact fibration_hoPullback_fst _ _

open HomotopicalAlgebra SSet.modelCategoryQuillen Limits in
/-- When `ψ` is a Kan fibration, the fibre product of the mapping space `Map(M, N)` and of the
point `φ` over `Map(M, X)`, the simplicial set of the maps from `M` to `N` that commute with
the maps to `X`, maps to the space of maps over the base, by constant homotopies, by a weak
homotopy equivalence: the space of maps over the base is the fibre product
`Map(M, N) ×_{Map(M, X)} {φ}` taken in spaces. -/
theorem isWeakEquivalence_pullback_lift_mapSpaceOver (φ : M ⟶ X) (ψ : N ⟶ X) [Fibration ψ] :
    IsWeakEquivalence (hoPullback.lift
      (pullback.condition (f := (ihom M).map ψ) (g := ihomPoint φ)) :
        pullback ((ihom M).map ψ) (ihomPoint φ) ⟶ mapSpaceOver φ ψ) :=
  isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left
    (IsPullback.of_hasPullback _ _)

end Kan

end HigherCat
