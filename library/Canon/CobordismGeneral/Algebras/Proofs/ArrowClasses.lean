import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Arrow classes when end points form a fibration

For a simplicial space `X` in which the end points of arrows, and the vertices of triangles, form
Kan fibrations, the homotopy category is computed with strict end points: every arrow comes from
a point of level `1`, two points give the same arrow exactly when an edge of level `1` whose two
images in level `0` are degenerate joins them, and composition is witnessed by triangles.

## Main results

* `CobordismGeneral.Algebras.exists_eq_ofEdge`
* `CobordismGeneral.Algebras.ofEdge_eq_ofEdge_iff`
* `CobordismGeneral.Algebras.isComposite_iff_exists_triangle`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat

namespace CobordismGeneral.Algebras

section Comparison

variable {W A B Z : SSet.{u}} {a : W ⟶ A} {b : W ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}

/-- Precomposition with the comparison into a homotopy fibre product. -/
theorem comp_hoPullback_lift {V : SSet.{u}} (r : V ⟶ W) (w : a ≫ f = b ≫ g) :
    r ≫ hoPullback.lift w = hoPullback.lift (a := r ≫ a) (b := r ≫ b)
      (show (r ≫ a) ≫ f = (r ≫ b) ≫ g by rw [Category.assoc, Category.assoc, w]) := by
  apply hoPullback.hom_ext
  · simp only [Category.assoc, hoPullback.lift_fst]
  · simp only [Category.assoc, hoPullback.lift_snd]
  · simp only [Category.assoc, hoPullback.lift_path]

/-- The comparison into a homotopy fibre product sends a vertex to its two images with the
constant path. -/
theorem hoPullback_lift_app (w : a ≫ f = b ≫ g) (v : W _⦋0⦌) :
    (hoPullback.lift w).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (hoPullback.lift (a := (SSet.const v : Δ[0] ⟶ W) ≫ a)
        (b := (SSet.const v : Δ[0] ⟶ W) ≫ b)
        (show ((SSet.const v : Δ[0] ⟶ W) ≫ a) ≫ f = ((SSet.const v : Δ[0] ⟶ W) ≫ b) ≫ g by
          rw [Category.assoc, Category.assoc, w])) := by
  rw [← comp_hoPullback_lift (SSet.const v) w, SSet.const_comp, SSet.yonedaEquiv_const]

end Comparison

variable (X : SimplicialObject SSet.{u})

/-- The end points of the arrows. -/
abbrev arrowEndsMap : X _⦋1⦌ ⟶ X _⦋0⦌ ⊗ X _⦋0⦌ :=
  lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The vertices of the triangles. -/
abbrev triangleVerticesMap : X _⦋2⦌ ⟶ X _⦋0⦌ ⊗ (X _⦋0⦌ ⊗ X _⦋0⦌) :=
  lift (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))

/-- An edge of level `1` moves no end point when both its images in level `0` are degenerate. -/
def FixesEnds {e e' : (X _⦋1⦌) _⦋0⦌} (γ : SSet.Edge e e') : Prop :=
  (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋1⦌) γ.edge =
      (X _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (edgeSource X e) ∧
    (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋1⦌) γ.edge =
      (X _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (edgeTarget X e)

variable {X} {x y z : (X _⦋0⦌) _⦋0⦌}

/-- An edge fixing the end points joins the two arrows in the space of arrows. -/
theorem π₀_mk_point_eq_of_fixesEnds {e e' : (X _⦋1⦌) _⦋0⦌} (γ : SSet.Edge e e')
    (hγ : FixesEnds X γ) (hx : edgeSource X e = x) (hy : edgeTarget X e = y)
    (hx' : edgeSource X e' = x) (hy' : edgeTarget X e' = y) :
    SSet.π₀.mk (mapSpace.point X e hx hy) = SSet.π₀.mk (mapSpace.point X e' hx' hy') := by
  let G : Δ[1] ⟶ X _⦋1⦌ := SSet.yonedaEquiv.symm γ.edge
  let pt : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌ := lift (SSet.const x) (SSet.const y)
  let q : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have w : G ≫ arrowEndsMap X = q ≫ pt := by
    subst hx hy
    ext : 1
    · refine SSet.yonedaEquiv.injective ?_
      simp only [G, q, pt, Category.assoc, lift_fst, SSet.comp_const, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact hγ.1
    · refine SSet.yonedaEquiv.injective ?_
      simp only [G, q, pt, Category.assoc, lift_snd, SSet.comp_const, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact hγ.2
  let H : Δ[1] ⟶ mapSpace X x y := hoPullback.lift w
  have hend : ∀ (i : Fin 2) (c : (X _⦋1⦌) _⦋0⦌) (hxc : edgeSource X c = x)
      (hyc : edgeTarget X c = y), (X _⦋1⦌).δ i γ.edge = c →
      (mapSpace X x y).δ i (SSet.yonedaEquiv H) = mapSpace.point X c hxc hyc := by
    intro i c hxc hyc hc
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv ((comp_hoPullback_lift _ w).trans
      (hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact hc
  exact SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv H)
    (hend 1 e hx hy γ.src_eq) (hend 0 e' hx' hy' γ.tgt_eq))

section ArrowEnds

variable [Fibration (arrowEndsMap X)]

/-- Every class of the space of arrows contains an arrow with constant paths. -/
theorem exists_π₀_mk_point_eq (c : SSet.π₀ (mapSpace X x y)) :
    ∃ (e : (X _⦋1⦌) _⦋0⦌) (hx : edgeSource X e = x) (hy : edgeTarget X e = y),
      SSet.π₀.mk (mapSpace.point X e hx hy) = c := by
  let pt : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌ := lift (SSet.const x) (SSet.const y)
  have h := IsPullback.of_hasPullback (arrowEndsMap X) pt
  obtain ⟨d, hd⟩ := (isWeakEquivalence_hoPullback_lift_of_fibration_fst h).bijective_mapπ₀.2 c
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective d
  rw [SSet.mapπ₀_mk] at hd
  have hs : (SSet.const v : Δ[0] ⟶ _) ≫ pullback.snd (arrowEndsMap X) pt = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hc := (SSet.const v : Δ[0] ⟶ _) ≫= h.w
  rw [← Category.assoc, ← Category.assoc, hs, Category.id_comp, SSet.const_comp] at hc
  have hx : edgeSource X ((pullback.fst (arrowEndsMap X) pt).app (op ⦋0⦌) v) = x := by
    have h₁ := congrArg (fun φ => SSet.yonedaEquiv (φ ≫ fst _ _)) hc
    simpa [SSet.yonedaEquiv_const, pt] using h₁
  have hy : edgeTarget X ((pullback.fst (arrowEndsMap X) pt).app (op ⦋0⦌) v) = y := by
    have h₁ := congrArg (fun φ => SSet.yonedaEquiv (φ ≫ snd _ _)) hc
    simpa [SSet.yonedaEquiv_const, pt] using h₁
  refine ⟨_, hx, hy, Eq.trans (congrArg SSet.π₀.mk ?_) hd⟩
  refine Eq.trans ?_ (hoPullback_lift_app h.w v).symm
  exact congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ (SSet.const_comp _ _).symm hs.symm)

/-- Every arrow of the homotopy category comes from a point of level `1`. -/
theorem exists_eq_ofEdge (u : HoArrow X) : ∃ e : (X _⦋1⦌) _⦋0⦌, u = HoArrow.ofEdge e := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨e, hx, hy, rfl⟩ := exists_π₀_mk_point_eq c
  exact ⟨e, HoArrow.mk_point_eq_ofEdge e hx hy⟩

/-- Arrows in one class of the space of arrows are joined by an edge fixing the end points. -/
theorem exists_fixesEnds_of_π₀_mk_point_eq {e e' : (X _⦋1⦌) _⦋0⦌} (hx : edgeSource X e = x)
    (hy : edgeTarget X e = y) (hx' : edgeSource X e' = x) (hy' : edgeTarget X e' = y)
    (h : SSet.π₀.mk (mapSpace.point X e hx hy) = SSet.π₀.mk (mapSpace.point X e' hx' hy')) :
    ∃ γ : SSet.Edge e e', FixesEnds X γ := by
  let pt : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌ := lift (SSet.const x) (SSet.const y)
  have hp := IsPullback.of_hasPullback (arrowEndsMap X) pt
  have hf : Fibration (pullback.snd (arrowEndsMap X) pt) := fibration_of_isPullback hp
  have := kanComplex_stdSimplex_zero.{u}
  have : SSet.KanComplex (pullback (arrowEndsMap X) pt) :=
    isFibrant_of_fibration (pullback.snd (arrowEndsMap X) pt)
  have hv : ∀ c : (X _⦋1⦌) _⦋0⦌, edgeSource X c = x → edgeTarget X c = y →
      (SSet.const c : Δ[0] ⟶ _) ≫ arrowEndsMap X = 𝟙 _ ≫ pt := by
    rintro c rfl rfl
    ext : 1 <;> simp [pt, SSet.const_comp]
  let v := SSet.yonedaEquiv (pullback.lift _ _ (hv e hx hy))
  let v' := SSet.yonedaEquiv (pullback.lift _ _ (hv e' hx' hy'))
  have himg : ∀ (c : (X _⦋1⦌) _⦋0⦌) (hxc : edgeSource X c = x) (hyc : edgeTarget X c = y),
      (hoPullback.lift hp.w).app (op ⦋0⦌) (SSet.yonedaEquiv (pullback.lift _ _ (hv c hxc hyc))) =
        mapSpace.point X c hxc hyc := by
    intro c hxc hyc
    rw [← SSet.yonedaEquiv_comp]
    exact congrArg SSet.yonedaEquiv ((comp_hoPullback_lift _ hp.w).trans
      (hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)))
  have hvv : SSet.π₀.mk v = SSet.π₀.mk v' := by
    refine (isWeakEquivalence_hoPullback_lift_of_fibration_fst hp).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, himg e hx hy, himg e' hx' hy']
    exact h
  obtain ⟨δ⟩ := nonempty_edge_of_π₀_mk_eq _ hvv
  have hfst : ∀ (c : (X _⦋1⦌) _⦋0⦌) (w : (SSet.const c : Δ[0] ⟶ _) ≫ arrowEndsMap X = 𝟙 _ ≫ pt),
      (pullback.fst (arrowEndsMap X) pt).app (op ⦋0⦌) (SSet.yonedaEquiv (pullback.lift _ _ w)) =
        c := fun c w => by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  let γ := δ.map (pullback.fst (arrowEndsMap X) pt)
  refine ⟨SSet.Edge.mk γ.edge (γ.src_eq.trans (hfst e (hv e hx hy)))
    (γ.tgt_eq.trans (hfst e' (hv e' hx' hy'))), ?_⟩
  have hw := congrArg (fun φ => φ.app (op ⦋1⦌) δ.edge) hp.w
  subst hx hy
  exact ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩

/-- Two points of level `1` give the same arrow exactly when an edge fixing the end points joins
them. -/
theorem ofEdge_eq_ofEdge_iff {e e' : (X _⦋1⦌) _⦋0⦌} :
    HoArrow.ofEdge e = HoArrow.ofEdge e' ↔ ∃ γ : SSet.Edge e e', FixesEnds X γ := by
  constructor
  · intro h
    have hs : edgeSource X e' = edgeSource X e := (congrArg HoArrow.src h).symm
    have ht : edgeTarget X e' = edgeTarget X e := (congrArg HoArrow.tgt h).symm
    rw [← HoArrow.mk_point_eq_ofEdge e rfl rfl, ← HoArrow.mk_point_eq_ofEdge e' hs ht] at h
    exact exists_fixesEnds_of_π₀_mk_point_eq rfl rfl hs ht
      (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
  · rintro ⟨γ, hγ⟩
    have hend : ∀ (i : Fin 2) (x : (X _⦋0⦌) _⦋0⦌),
        (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋1⦌) γ.edge =
          (X _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x →
        (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) e' = x := by
      intro i x hx
      rw [← γ.tgt_eq]
      refine (NatTrans.naturality_apply (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
        (SimplexCategory.δ (0 : Fin 2)).op γ.edge).trans ?_
      rw [hx]
      exact (Functor.map_comp_apply (X _⦋0⦌) _ _ _).symm.trans
        ((congrArg (fun θ => (X _⦋0⦌).map θ x)
          (Quiver.Hom.unop_inj (Subsingleton.elim _ (𝟙 ⦋0⦌)) :
            _ = 𝟙 (op (⦋0⦌ : SimplexCategory)))).trans (Functor.map_id_apply _ _ _))
    have hs := hend 0 _ hγ.1
    have ht := hend 1 _ hγ.2
    rw [← HoArrow.mk_point_eq_ofEdge e rfl rfl, ← HoArrow.mk_point_eq_ofEdge e' hs ht]
    exact congrArg (fun c => (⟨_, _, c⟩ : HoArrow X))
      (π₀_mk_point_eq_of_fixesEnds γ hγ rfl rfl hs ht)

end ArrowEnds

section Triangles

variable [Fibration (triangleVerticesMap X)]

/-- Every class of composition witnesses contains a triangle with constant paths. -/
theorem exists_π₀_mk_compPoint_eq (c : SSet.π₀ (compSpace X x y z)) :
    ∃ (t : (X _⦋2⦌) _⦋0⦌) (hx : triangleVertex X t 0 = x) (hy : triangleVertex X t 1 = y)
      (hz : triangleVertex X t 2 = z), SSet.π₀.mk (compSpace.point X t hx hy hz) = c := by
  let pt : Δ[0] ⟶ X _⦋0⦌ ⊗ (X _⦋0⦌ ⊗ X _⦋0⦌) :=
    lift (SSet.const x) (lift (SSet.const y) (SSet.const z))
  have h := IsPullback.of_hasPullback (triangleVerticesMap X) pt
  obtain ⟨d, hd⟩ := (isWeakEquivalence_hoPullback_lift_of_fibration_fst h).bijective_mapπ₀.2 c
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective d
  rw [SSet.mapπ₀_mk] at hd
  have hs : (SSet.const v : Δ[0] ⟶ _) ≫ pullback.snd (triangleVerticesMap X) pt = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hc := (SSet.const v : Δ[0] ⟶ _) ≫= h.w
  rw [← Category.assoc, ← Category.assoc, hs, Category.id_comp, SSet.const_comp] at hc
  have hx : triangleVertex X ((pullback.fst (triangleVerticesMap X) pt).app (op ⦋0⦌) v) 0 = x := by
    have h₁ := congrArg (fun φ => SSet.yonedaEquiv (φ ≫ fst _ _)) hc
    simpa [SSet.yonedaEquiv_const, pt] using h₁
  have hy : triangleVertex X ((pullback.fst (triangleVerticesMap X) pt).app (op ⦋0⦌) v) 1 = y := by
    have h₁ := congrArg (fun φ => SSet.yonedaEquiv (φ ≫ snd _ _ ≫ fst _ _)) hc
    simpa [SSet.yonedaEquiv_const, pt] using h₁
  have hz : triangleVertex X ((pullback.fst (triangleVerticesMap X) pt).app (op ⦋0⦌) v) 2 = z := by
    have h₁ := congrArg (fun φ => SSet.yonedaEquiv (φ ≫ snd _ _ ≫ snd _ _)) hc
    simpa [SSet.yonedaEquiv_const, pt] using h₁
  refine ⟨_, hx, hy, hz, Eq.trans (congrArg SSet.π₀.mk ?_) hd⟩
  refine Eq.trans ?_ (hoPullback_lift_app h.w v).symm
  exact congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ (SSet.const_comp _ _).symm hs.symm)

/-- Composition of arrows is witnessed by triangles. -/
theorem isComposite_iff_exists_triangle (u v w : HoArrow X) :
    HoArrow.IsComposite u v w ↔ ∃ t : (X _⦋2⦌) _⦋0⦌,
      u = HoArrow.ofEdge ((X.δ 2).app (op ⦋0⦌) t) ∧ v = HoArrow.ofEdge ((X.δ 0).app (op ⦋0⦌) t) ∧
        w = HoArrow.ofEdge ((X.δ 1).app (op ⦋0⦌) t) := by
  constructor
  · rintro ⟨x, y, z, u', v', w', ⟨p, h1, h2, h3⟩, rfl, rfl, rfl⟩
    obtain ⟨t, hx, hy, hz, ht⟩ := exists_π₀_mk_compPoint_eq (SSet.π₀.mk p)
    have key : ∀ {K : SSet.{u}} (φ : compSpace X x y z ⟶ K),
        SSet.π₀.mk (φ.app (op ⦋0⦌) (compSpace.point X t hx hy hz)) =
          SSet.π₀.mk (φ.app (op ⦋0⦌) p) := fun φ => by
      rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, ht]
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [← h1, ← key, compSpace.first_point]
      exact HoArrow.mk_point_eq_ofEdge _ _ _
    · rw [← h2, ← key, compSpace.second_point]
      exact HoArrow.mk_point_eq_ofEdge _ _ _
    · rw [← h3, ← key, compSpace.composite_point]
      exact HoArrow.mk_point_eq_ofEdge _ _ _
  · rintro ⟨t, rfl, rfl, rfl⟩
    exact HoArrow.isComposite_of_triangle t

end Triangles

end CobordismGeneral.Algebras
