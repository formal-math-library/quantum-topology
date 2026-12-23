import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathSquare
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.EdgeHom
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Naturality along arrows of paths

Every arrow of a constant simplicial space is determined by two paths. So a map into the space
of arrows of a Segal space intertwines, for every such arrow, the images under its maps of
sources and of targets. A point of the space of paths gives an arrow between its ends, naturally
in arrows of paths and strictly in maps; so a homotopy of maps gives natural arrows between their
values.

## Main definitions and results

* `HigherCat.HoPoint.exists_pathArrow_comp`
* `HigherCat.HoPoint.comp_map_comm_of_edgeMap`
* `HigherCat.pathSpaceArrow`, with `HigherCat.pathSpaceArrow_map` and
  `HigherCat.HoPoint.pathSpaceArrow_natural`
* `HigherCat.homotopyPath`, with its ends
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Homotopy

variable {K L : SSet.{u}} {f g : K ⟶ L}

/-- The family of paths of a homotopy. -/
noncomputable def homotopyPath (H : SSet.Homotopy f g) : K ⟶ pathSpace L :=
  MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) K).hom ≫ H.h)

/-- The paths of a homotopy start at the first map. -/
theorem homotopyPath_ev_zero (H : SSet.Homotopy f g) :
    homotopyPath H ≫ pathSpace.ev L 0 = f := by
  rw [homotopyPath, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
    ← Category.assoc]
  refine Eq.trans (congrArg (· ≫ H.h) ?_) H.h₀
  ext : 1 <;> simp

/-- The paths of a homotopy end at the second map. -/
theorem homotopyPath_ev_one (H : SSet.Homotopy f g) :
    homotopyPath H ≫ pathSpace.ev L 1 = g := by
  rw [homotopyPath, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
    ← Category.assoc]
  refine Eq.trans (congrArg (· ≫ H.h) ?_) H.h₁
  ext : 1 <;> simp

/-- A square of homotopies gives a square of their families of paths. -/
theorem homotopyPath_comp {K' L' : SSet.{u}} {f' g' : K' ⟶ L'} (H : SSet.Homotopy f g)
    (H' : SSet.Homotopy f' g') (a : K' ⟶ K) (b : L ⟶ L')
    (h : a ▷ (Δ[1] : SSet.{u}) ≫ H.h ≫ b = H'.h) :
    a ≫ homotopyPath H ≫ (ihom Δ[1]).map b = homotopyPath H' := by
  rw [homotopyPath, homotopyPath, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left, ← h]
  refine congrArg MonoidalClosed.curry ?_
  simp only [← Category.assoc]
  congr 2

end Homotopy

namespace HoPoint

variable {K : SSet.{u}} [SSet.KanComplex K] {hK : IsSegalSpace (constSimplicialSpace K)}

/-- An arrow of a constant simplicial space carries one path arrow to another. -/
theorem exists_pathArrow_comp {x y : HoPoint hK} (t : x ⟶ y) :
    ∃ (c : HoPoint hK) (p : c ⟶ x) (q : c ⟶ y) (P Q : Δ[1] ⟶ K),
      intervalVertex 0 ≫ P = SSet.const c.point ∧ intervalVertex 1 ≫ P = SSet.const x.point ∧
      intervalVertex 0 ≫ Q = SSet.const c.point ∧ intervalVertex 1 ≫ Q = SSet.const y.point ∧
      arrow p = pathArrow P ∧ arrow q = pathArrow Q ∧ p ≫ t = q := by
  have := kanComplex_tensor K K
  have := kanComplex_tensor K (K ⊗ K)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective t
  obtain ⟨c, P, Q, hP₀, hP₁, hQ₀, hQ₁, ht⟩ :=
    mapSpace.exists_eq_pathPoint (constSimplicialSpace K) (SSet.yonedaEquiv.symm t)
  obtain rfl : t = SSet.yonedaEquiv (mapSpace.pathPoint (constSimplicialSpace K) c P Q hP₀ hP₁ hQ₀ hQ₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 ht
  change intervalVertex 0 ≫ P = SSet.const c at hP₀
  change intervalVertex 0 ≫ Q = SSet.const c at hQ₀
  have hc : ∀ i, intervalVertex i ≫ (SSet.const c : Δ[1] ⟶ K) = SSet.const c :=
    fun i => SSet.comp_const _ _
  have : SSet.KanComplex ((constSimplicialSpace K) _⦋1⦌) := ‹SSet.KanComplex K›
  have : SSet.KanComplex ((constSimplicialSpace K) _⦋0⦌ ⊗ (constSimplicialSpace K) _⦋0⦌) := kanComplex_tensor K K
  have : SSet.KanComplex ((constSimplicialSpace K) _⦋0⦌) := ‹SSet.KanComplex K›
  have : SSet.KanComplex ((constSimplicialSpace K) _⦋2⦌) := ‹SSet.KanComplex K›
  have : SSet.KanComplex ((constSimplicialSpace K) _⦋0⦌ ⊗
      ((constSimplicialSpace K) _⦋0⦌ ⊗ (constSimplicialSpace K) _⦋0⦌)) := kanComplex_tensor K (K ⊗ K)
  -- the arrows with the given paths
  have hw : ∀ {z : HoPoint hK} (R : Δ[1] ⟶ K) (h₀ : intervalVertex 0 ≫ R = SSet.const c)
      (h₁ : intervalVertex 1 ≫ R = SSet.const z.point),
      arrow (p := (⟨c⟩ : HoPoint hK)) (q := z) (SSet.π₀.mk (SSet.yonedaEquiv
        (mapSpace.pathPoint (constSimplicialSpace K) c (SSet.const c) R (hc 0) (hc 1) h₀ h₁))) =
          pathArrow R := by
    intro z R h₀ h₁
    obtain rfl : pathEnd R 0 = c :=
      (congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _)
    obtain ⟨z⟩ := z
    obtain rfl : pathEnd R 1 = z :=
      (congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _)
    rfl
  refine ⟨⟨c⟩, SSet.π₀.mk (SSet.yonedaEquiv
      (mapSpace.pathPoint (constSimplicialSpace K) c (SSet.const c) P (hc 0) (hc 1) hP₀ hP₁)),
    SSet.π₀.mk (SSet.yonedaEquiv
      (mapSpace.pathPoint (constSimplicialSpace K) c (SSet.const c) Q (hc 0) (hc 1) hQ₀ hQ₁)), P, Q,
    hP₀, hP₁, hQ₀, hQ₁, hw P hP₀ hP₁, hw Q hQ₀ hQ₁, ?_⟩
  refine composite_eq hK ?_
  have hid : ∀ (R R' : Δ[1] ⟶ K) {u v : K _⦋0⦌}
      (h₀ : intervalVertex 0 ≫ R = SSet.const c) (h₁ : intervalVertex 1 ≫ R = SSet.const u)
      (h₀' : intervalVertex 0 ≫ R' = SSet.const c) (h₁' : intervalVertex 1 ≫ R' = SSet.const v),
      mapSpace.pathEquiv (constSimplicialSpace K) R R' h₀ h₁ h₀' h₁'
          (SSet.π₀.mk (mapSpace.idPoint (constSimplicialSpace K) c)) =
        SSet.π₀.mk (SSet.yonedaEquiv
          (mapSpace.pathPoint (constSimplicialSpace K) c R R' h₀ h₁ h₀' h₁')) := by
    intro R R' u v h₀ h₁ h₀' h₁'
    exact pathEquiv_mk_point_eq (Z := constSimplicialSpace K) c rfl rfl R R' h₀ h₁ h₀' h₁'
  have key := (isComposite_pathEquiv_iff (constSimplicialSpace K) (SSet.const c) P Q (hc 0) (hc 1)
    hP₀ hP₁ hQ₀ hQ₁ (SSet.π₀.mk (mapSpace.idPoint (constSimplicialSpace K) c)) _ _).1
    (isComposite_idPoint_left (constSimplicialSpace K) (hK.1 0)
      (SSet.π₀.mk (mapSpace.idPoint (constSimplicialSpace K) c)))
  rw [hid, hid, hid] at key
  exact key

/-- **A map into the space of arrows intertwines its maps of sources and of targets** along
every arrow of paths. -/
theorem comp_map_comm_of_edgeMap {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    (E : K ⟶ Z _⦋1⦌) (f g : K ⟶ Z _⦋0⦌)
    (hf : E ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = f)
    (hg : E ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = g) {x y : HoPoint hK} (t : x ⟶ y)
    (e : (map (hZ' := hZ) (constSpaceMap f ≫ constMap Z)).obj x ⟶
      (map (hZ' := hZ) (constSpaceMap g ≫ constMap Z)).obj x)
    (he : arrow e = HoArrow.ofEdge (E.app (op ⦋0⦌) x.point))
    (e' : (map (hZ' := hZ) (constSpaceMap f ≫ constMap Z)).obj y ⟶
      (map (hZ' := hZ) (constSpaceMap g ≫ constMap Z)).obj y)
    (he' : arrow e' = HoArrow.ofEdge (E.app (op ⦋0⦌) y.point)) :
    e ≫ (map (constSpaceMap g ≫ constMap Z)).map t =
      (map (constSpaceMap f ≫ constMap Z)).map t ≫ e' := by
  obtain ⟨c, p, q, P, Q, hP₀, hP₁, hQ₀, hQ₁, hp, hq, rfl⟩ := exists_pathArrow_comp t
  let F := map (hZ := hK) (hZ' := hZ) (constSpaceMap f ≫ constMap Z)
  let G := map (hZ := hK) (hZ' := hZ) (constSpaceMap g ≫ constMap Z)
  have hpt : ∀ (k : K ⟶ Z _⦋0⦌) (z : HoPoint hK),
      ((map (hZ' := hZ) (constSpaceMap k ≫ constMap Z)).obj z).point = k.app _ z.point :=
    fun k z => constMap_app_zero_apply Z _
  -- the arrow over the common point
  let ec : F.obj c ⟶ G.obj c := edgeHom (E.app (op ⦋0⦌) c.point)
    ((congrArg (fun k => k.app (op ⦋0⦌) c.point) hf).trans (hpt f c).symm)
    ((congrArg (fun k => k.app (op ⦋0⦌) c.point) hg).trans (hpt g c).symm)
  have hec : arrow ec = HoArrow.ofEdge (E.app (op ⦋0⦌) c.point) := arrow_edgeHom _ _ _
  have key : ∀ {z : HoPoint hK} (r : c ⟶ z) (R : Δ[1] ⟶ K)
      (_ : intervalVertex 0 ≫ R = SSet.const c.point)
      (_ : intervalVertex 1 ≫ R = SSet.const z.point) (_ : arrow r = pathArrow R)
      (w : F.obj z ⟶ G.obj z) (_ : arrow w = HoArrow.ofEdge (E.app (op ⦋0⦌) z.point)),
      ec ≫ G.map r = F.map r ≫ w := by
    intro z r R h₀ h₁ hr w hw
    have hmap : ∀ (k : K ⟶ Z _⦋0⦌),
        arrow ((map (hZ' := hZ) (constSpaceMap k ≫ constMap Z)).map r) =
          (pathArrow (R ≫ k)).map (constMap Z) := fun k => by
      rw [arrow_map, hr, ← HoArrow.map_map, pathArrow_map]
    refine comp_eq_comp_of_edgePath (R ≫ E) (by rw [← Category.assoc, h₀, SSet.const_comp])
      (by rw [← Category.assoc, h₁, SSet.const_comp]) (R ≫ f) (R ≫ g)
      (by rw [Category.assoc, hf]) (by rw [Category.assoc, hg]) ec hec w hw
      (F.map r) (hmap f) (G.map r) (hmap g)
  have hp' := key p P hP₀ hP₁ hp e he
  have hq' := key (p ≫ t) Q hQ₀ hQ₁ hq e' he'
  have : IsIso p := isIso_constSpace p
  rw [Functor.map_comp, Functor.map_comp, reassoc_of% hp', Category.assoc,
    cancel_epi (F.map p)] at hq'
  exact hq'

end HoPoint

section PathSpace

variable {L L' : SSet.{u}} [SSet.KanComplex L] [SSet.KanComplex L']

/-- A path is reached by one arrow from the constant path at its start, with trivial start. -/
theorem existsUnique_arrow_from_const (Q : (pathSpace L) _⦋0⦌) :
    ∃! u : HoArrow (constSimplicialSpace (pathSpace L)),
      u.src = (pathSpace.const L).app (op ⦋0⦌) ((pathSpace.ev L 0).app (op ⦋0⦌) Q) ∧
        u.tgt = Q ∧ u.map (constSpaceMap (pathSpace.ev L 0)) =
          HoArrow.id ((pathSpace.ev L 0).app (op ⦋0⦌) Q) := by
  have := kanComplex_pathSpace L
  let hP : IsSegalSpace (constSimplicialSpace (pathSpace L)) := isSegalSpace_const _
  let hL : IsSegalSpace (constSimplicialSpace L) := isSegalSpace_const _
  let x := (pathSpace.ev L 0).app (op ⦋0⦌) Q
  let E := HoPoint.map (hZ := hP) (hZ' := hL) (constSpaceMap (pathSpace.ev L 0))
  have hx : (E.obj ⟨(pathSpace.const L).app (op ⦋0⦌) x⟩).point = x :=
    congrArg (fun k => k.app (op ⦋0⦌) x) (pathSpace.const_ev L 0)
  obtain ⟨g, hg⟩ := HoPoint.exists_arrow_eq (hZ := hL) (HoArrow.id x)
    (p := E.obj ⟨(pathSpace.const L).app (op ⦋0⦌) x⟩) (q := E.obj ⟨Q⟩) hx.symm rfl
  obtain ⟨u, rfl⟩ := (mapSpace.bijective_mapπ₀_map (constSpaceMap (pathSpace.ev L 0))
    (fun _ => kanComplex_pathSpace L) (fun _ => ‹SSet.KanComplex L›)
    (fun _ => isWeakEquivalence_pathSpace_ev L 0) _ Q).2 g
  refine ⟨HoPoint.arrow (hZ := hP) (p := ⟨_⟩) (q := ⟨Q⟩) u, ⟨rfl, rfl, hg⟩, ?_⟩
  rintro w ⟨hs, ht, hw⟩
  obtain ⟨w, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hP) w (p := ⟨_⟩) (q := ⟨Q⟩) hs ht
  exact congrArg HoPoint.arrow (eq_of_map_ev_zero_eq hP w u (hw.trans hg.symm))

/-- The arrow between the ends of a point of the space of paths. -/
noncomputable def pathSpaceArrow (Q : (pathSpace L) _⦋0⦌) : HoArrow (constSimplicialSpace L) :=
  (existsUnique_arrow_from_const Q).exists.choose.map (constSpaceMap (pathSpace.ev L 1))

/-- It starts at the start. -/
theorem src_pathSpaceArrow (Q : (pathSpace L) _⦋0⦌) :
    (pathSpaceArrow Q).src = (pathSpace.ev L 0).app (op ⦋0⦌) Q :=
  (congrArg ((pathSpace.ev L 1).app (op ⦋0⦌))
    (existsUnique_arrow_from_const Q).exists.choose_spec.1).trans
    (congrArg (fun k : L ⟶ L => k.app (op ⦋0⦌) ((pathSpace.ev L 0).app (op ⦋0⦌) Q))
      (pathSpace.const_ev L 1))

/-- It ends at the end. -/
theorem tgt_pathSpaceArrow (Q : (pathSpace L) _⦋0⦌) :
    (pathSpaceArrow Q).tgt = (pathSpace.ev L 1).app (op ⦋0⦌) Q :=
  congrArg ((pathSpace.ev L 1).app (op ⦋0⦌))
    (existsUnique_arrow_from_const Q).exists.choose_spec.2.1

/-- A map carries the arrow of a path to that of its image. -/
theorem pathSpaceArrow_map (φ : L ⟶ L') (Q : (pathSpace L) _⦋0⦌) :
    (pathSpaceArrow Q).map (constSpaceMap φ) =
      pathSpaceArrow (((ihom Δ[1]).map φ).app (op ⦋0⦌) Q) := by
  obtain ⟨hs, ht, hm⟩ := (existsUnique_arrow_from_const Q).exists.choose_spec
  let Q' := ((ihom Δ[1]).map φ).app (op ⦋0⦌) Q
  have hev : ∀ i, ((ihom Δ[1]).map φ) ≫ pathSpace.ev L' i = pathSpace.ev L i ≫ φ :=
    pathSpace.map_ev φ
  have hx : (pathSpace.ev L' 0).app (op ⦋0⦌) Q' = φ.app _ ((pathSpace.ev L 0).app (op ⦋0⦌) Q) :=
    congrArg (fun k => k.app (op ⦋0⦌) Q) (hev 0)
  have hc : pathSpace.const L ≫ (ihom Δ[1]).map φ = φ ≫ pathSpace.const L' := by
    rw [pathSpace.const, pathSpace.const, ← MonoidalClosed.curry_natural_right,
      ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
  have e : (existsUnique_arrow_from_const Q).exists.choose.map
      (constSpaceMap ((ihom Δ[1]).map φ)) =
        (existsUnique_arrow_from_const Q').exists.choose := by
    refine (existsUnique_arrow_from_const Q').unique ⟨?_, ?_, ?_⟩
      (existsUnique_arrow_from_const Q').exists.choose_spec
    · refine (congrArg (((ihom Δ[1]).map φ).app (op ⦋0⦌)) hs).trans ?_
      exact (congrArg (fun k : L ⟶ pathSpace L' => k.app (op ⦋0⦌)
        ((pathSpace.ev L 0).app (op ⦋0⦌) Q)) hc).trans
        (congrArg ((pathSpace.const L').app (op ⦋0⦌)) hx.symm)
    · exact congrArg (((ihom Δ[1]).map φ).app (op ⦋0⦌)) ht
    · rw [HoArrow.map_map, ← Functor.map_comp, hev, Functor.map_comp, ← HoArrow.map_map, hm,
        HoArrow.map_id_arrow, hx]
      rfl
  rw [pathSpaceArrow, pathSpaceArrow, HoArrow.map_map, ← Functor.map_comp, ← hev,
    Functor.map_comp, ← HoArrow.map_map, e]

/-- Arrows between two functors with a common section, the first faithful, are natural when
they are the second images of arrows from the section with trivial first image. -/
theorem comp_map_comm_of_section {C D : Type*} [Category C] [Category D] (E₀ E₁ : C ⥤ D)
    (σ : D ⥤ C) (h₀ : σ ⋙ E₀ = 𝟭 D) (h₁ : σ ⋙ E₁ = 𝟭 D)
    (hf : ∀ {P Q : C} (f g : P ⟶ Q), E₀.map f = E₀.map g → f = g) {P Q : C} (w : P ⟶ Q)
    (u : σ.obj (E₀.obj P) ⟶ P) (v : σ.obj (E₀.obj Q) ⟶ Q)
    (hu : E₀.map u = eqToHom (Functor.congr_obj h₀ _))
    (hv : E₀.map v = eqToHom (Functor.congr_obj h₀ _)) (a : E₀.obj P ⟶ E₁.obj P)
    (b : E₀.obj Q ⟶ E₁.obj Q) (ha : E₁.map u = eqToHom (Functor.congr_obj h₁ _) ≫ a)
    (hb : E₁.map v = eqToHom (Functor.congr_obj h₁ _) ≫ b) :
    a ≫ E₁.map w = E₀.map w ≫ b := by
  have k₀ := Functor.congr_hom h₀ (E₀.map w)
  have k₁ := Functor.congr_hom h₁ (E₀.map w)
  simp only [Functor.comp_map, Functor.id_map] at k₀ k₁
  have key : u ≫ w = σ.map (E₀.map w) ≫ v := hf _ _ (by
    rw [Functor.map_comp, Functor.map_comp, hu, hv, k₀]
    simp)
  have h := congrArg E₁.map key
  rw [Functor.map_comp, Functor.map_comp, ha, hb, k₁] at h
  simpa [cancel_epi] using h

namespace HoPoint

/-- **The arrows of paths are natural** along arrows between paths. -/
theorem pathSpaceArrow_natural {hP : IsSegalSpace (constSimplicialSpace (pathSpace L))}
    {hL : IsSegalSpace (constSimplicialSpace L)} {P Q : HoPoint hP} (w : P ⟶ Q)
    (a : (map (hZ' := hL) (constSpaceMap (pathSpace.ev L 0))).obj P ⟶
      (map (hZ' := hL) (constSpaceMap (pathSpace.ev L 1))).obj P)
    (ha : arrow a = pathSpaceArrow P.point)
    (b : (map (hZ' := hL) (constSpaceMap (pathSpace.ev L 0))).obj Q ⟶
      (map (hZ' := hL) (constSpaceMap (pathSpace.ev L 1))).obj Q)
    (hb : arrow b = pathSpaceArrow Q.point) :
    a ≫ (map (constSpaceMap (pathSpace.ev L 1))).map w =
      (map (constSpaceMap (pathSpace.ev L 0))).map w ≫ b := by
  let E := fun i => map (hZ := hP) (hZ' := hL) (constSpaceMap (pathSpace.ev L i))
  let σ := map (hZ := hL) (hZ' := hP) (constSpaceMap (pathSpace.const L))
  have hσ : ∀ i, σ ⋙ E i = 𝟭 (HoPoint hL) := fun i => by
    rw [← map_comp, ← Functor.map_comp, pathSpace.const_ev, CategoryTheory.Functor.map_id,
      map_id]
  have lift : ∀ R : HoPoint hP, ∃ u : σ.obj ((E 0).obj R) ⟶ R,
      (E 0).map u = eqToHom (Functor.congr_obj (hσ 0) _) ∧
      ∀ c : (E 0).obj R ⟶ (E 1).obj R, arrow c = pathSpaceArrow R.point →
        (E 1).map u = eqToHom (Functor.congr_obj (hσ 1) _) ≫ c := by
    intro R
    obtain ⟨hs, ht, hm⟩ := (existsUnique_arrow_from_const R.point).exists.choose_spec
    obtain ⟨u, hu⟩ := exists_arrow_eq (hZ := hP)
      (existsUnique_arrow_from_const R.point).exists.choose (p := σ.obj ((E 0).obj R)) (q := R)
      hs ht
    refine ⟨u, arrow_injective ?_, fun c hc => arrow_injective ?_⟩
    · rw [arrow_map, hu, hm, arrow_eqToHom]
      exact congrArg HoArrow.id
        (congrArg HoPoint.point (Functor.congr_obj (hσ 0) ((E 0).obj R))).symm
    · refine ((arrow_map _ _).trans (congrArg (HoArrow.map _) hu)).trans (hc.symm.trans ?_)
      have cast : ∀ {p p' q : HoPoint hL} (e : p' = p) (v : p ⟶ q),
          arrow (eqToHom e ≫ v) = arrow v := by
        intro p p' q e v
        subst e
        rw [eqToHom_refl, Category.id_comp]
      exact (cast _ c).symm
  obtain ⟨u, hu₀, hu₁⟩ := lift P
  obtain ⟨v, hv₀, hv₁⟩ := lift Q
  exact comp_map_comm_of_section (E 0) (E 1) σ (hσ 0) (hσ 1)
    (fun f g h => eq_of_map_ev_zero_eq hP f g (congrArg arrow h)) w u v hu₀ hv₀ a b (hu₁ a ha)
    (hv₁ b hb)

end HoPoint

end PathSpace

end HigherCat
