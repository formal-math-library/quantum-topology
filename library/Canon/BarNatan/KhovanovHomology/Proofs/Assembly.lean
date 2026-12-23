/-
The integer of a closed surface in four-space, from functoriality up to sign.
-/
import Canon.BarNatan.MovieMap.Proofs.Consequences
import Canon.Lemmas.BarNatan.BracketReorder
import Canon.Lemmas.BarNatan.CrossinglessHomology
import Canon.Lemmas.BarNatan.CrossinglessOver

/-!
# The integer of a closed surface, from functoriality up to sign

The homology of the empty diagram is `ℤ` in degree `0`, so the endomorphism of a movie is a
multiplication, which the reordering of states does not change; functoriality up to sign makes
its absolute value an isotopy invariant.
-/

open CategoryTheory

namespace BarNatan

/-- There is one record of an oriented link diagram without crossings and without closed
curves. -/
theorem OrientedTangleDiagram.eq_of_empty {T T' : OrientedTangleDiagram []}
    (hc : T.numCrossings = 0) (hl : T.arcs.loops = 0) (hc' : T'.numCrossings = 0)
    (hl' : T'.arcs.loops = 0) : T = T' := by
  have hreg : ∀ U : OrientedTangleDiagram [], U.numCrossings = 0 → U.arcs.loops = 0 →
      U.regions = 1 := by
    intro U hUc hUl
    have hE : IsEmpty (ArcEnd (Fin U.numCrossings) (fun _ => 4) ([] : List Bool).length) :=
      ⟨fun x => x.elim (fun q => q.elim0) fun y => (Fin.cast hUc y.1).elim0⟩
    have h := U.isRegions.2.2.2.2
    have hp : U.arcs.numPieces = 0 := by
      simp [ArcDiagram.numPieces]
    have hf : U.arcs.numFaces = 0 := by
      simp [ArcDiagram.numFaces, Diagram.numCycles]
    omega
  have hr := hreg T hc hl
  have hr' := hreg T' hc' hl'
  obtain ⟨⟨n, ⟨pair, hpp, hpn, l⟩, odd, reg, region, base, sides, hR⟩, start, s1, s2, s3, left,
    s4⟩ := T
  obtain ⟨⟨n', ⟨pair', hpp', hpn', l'⟩, odd', reg', region', base', sides', hR'⟩, start', t1, t2,
    t3, left', t4⟩ := T'
  simp only at hc hl hc' hl' hr hr'
  subst hc hl hc' hl' hr hr'
  have hE : IsEmpty (ArcEnd (Fin 0) (fun _ => 4) ([] : List Bool).length) :=
    ⟨fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0⟩
  obtain rfl : pair = pair' := Subsingleton.elim _ _
  obtain rfl : odd = odd' := Subsingleton.elim _ _
  obtain rfl : region = region' := Subsingleton.elim _ _
  obtain rfl : base = base' := Subsingleton.elim _ _
  obtain rfl : sides = sides' := funext fun x => x.elim0
  obtain rfl : start = start' := Subsingleton.elim _ _
  obtain rfl : left = left' := funext fun x => x.elim0
  rfl

/-- The homology in degree `0` of the bracket of the empty diagram is `ℤ`. -/
theorem nonempty_homology_zero_iso_int (E : OrientedTangleDiagram []) (hc : E.numCrossings = 0)
    (hl : E.arcs.loops = 0) (so : LinearOrder (Fin E.numCrossings → Bool)) :
    Nonempty ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj
      ⟨(toKob 0).obj (khovanovBracket E Fin.instLinearOrder so)⟩ ≅ ModuleCat.of ℤ ℤ) := by
  let F := khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier
  let K := (toKob 0).obj (khovanovBracket E Fin.instLinearOrder so)
  let C := ((Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj
  have hf : (C.sc 0).f = 0 := by
    refine Limits.IsZero.eq_of_src ?_ _ _
    change Limits.IsZero ((Mat_.lift F).obj (K.obj.X ((ComplexShape.up ℤ).prev 0)))
    rw [CochainComplex.prev]
    exact (Mat_.lift F).map_isZero
      (@isZero_of_isEmpty _ _ _ _ (isEmpty_bracket_X_of_crossingless hc _ so _ (by omega)))
  have hg : (C.sc 0).g = 0 := by
    refine Limits.IsZero.eq_of_tgt ?_ _ _
    change Limits.IsZero ((Mat_.lift F).obj (K.obj.X ((ComplexShape.up ℤ).next 0)))
    rw [CochainComplex.next]
    exact (Mat_.lift F).map_isZero
      (@isZero_of_isEmpty _ _ _ _ (isEmpty_bracket_X_of_crossingless hc _ so _ (by omega)))
  let e : (homology F 0).obj ⟨K⟩ ≅ (Mat_.lift F).obj (K.obj.X 0) :=
    (ShortComplex.HomologyData.ofZeros _ hf hg).left.homologyIso
  have hone : (cubeLayer E.Crossing E.numNegative 0).card = 1 := Finset.card_eq_one.2
    ⟨crossinglessState hc, Finset.ext fun a =>
      ⟨fun _ => Finset.mem_singleton.2 (state_eq_of_crossingless hc _ _),
        fun _ => (mem_cubeLayer_of_crossingless hc a 0).2 rfl⟩⟩
  let _ : Unique (K.obj.X 0).ι :=
    (finCongr hone).unique
  have := isEmpty_loop_smoothing_of_crossingless E hc hl
    (cubeVertex so E.numNegative 0 (default : (K.obj.X 0).ι))
  exact ⟨e ≪≫ Limits.biproductUniqueIso (fun j : (K.obj.X 0).ι => F.obj ((K.obj.X 0).X j)) ≪≫
    (LinearEquiv.funUnique (Finset (E.smoothing (cubeVertex so E.numNegative 0
      (default : (K.obj.X 0).ι))).Loop) ℤ ℤ).toModuleIso⟩

/-- An endomorphism of a group isomorphic to `ℤ` is the multiplication by one integer. -/
theorem exists_forall_hom_eq_zsmul {M : ModuleCat.{0} ℤ} (h : Nonempty (M ≅ ModuleCat.of ℤ ℤ))
    (f : M ⟶ M) : ∃ c : ℤ, ∀ x, f x = c • x := by
  obtain ⟨e⟩ := h
  refine ⟨e.toLinearEquiv (f (e.toLinearEquiv.symm 1)), fun x => e.toLinearEquiv.injective ?_⟩
  conv_lhs => rw [show x = e.toLinearEquiv x • e.toLinearEquiv.symm 1 by
    rw [← map_zsmul, zsmul_eq_mul, mul_one]; simp]
  simp [mul_comm]

/-- The integer of a closed surface exists, given that every cobordism is presented by a movie
and that the chain map of a movie depends only on the isotopy class up to homotopy and sign. -/
theorem exists_natAbs_khovanovHomology_of_closed_surface_of
    (hex :
      ∃ (R : ∀ X : OrientedTangleDiagram [], Knot.Frame X.toCode → OrientedTangleDiagram [])
          (Φ : ∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode),
            Knot.Frame (R X F).toCode),
        (∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode),
          (⟨(R X F).toCode, Φ X F⟩ : Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z) =
            ⟨X.toCode, F⟩) ∧
        ∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
          (S : Knot.LinkCobordism (Φ X F₀).link (Φ Y F₁).link),
          ∃ (m : Movie (R X F₀) (R Y F₁))
            (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
            m.toKnot.Represents (Φ X F₀) J (Φ Y F₁) S)
    (hiso : ∀ so, IsFunctorialUpToSign so) (E : OrientedTangleDiagram [])
    (hc : E.numCrossings = 0) (hl : E.arcs.loops = 0) :
    (∀ so : LinearOrder (Fin E.numCrossings → Bool),
      Nonempty ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj
          ⟨(toKob 0).obj (khovanovBracket E Fin.instLinearOrder so)⟩ ≅ ModuleCat.of ℤ ℤ) ∧
      ∀ i : ℤ, i ≠ 0 → Limits.IsZero
        ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
          ⟨(toKob 0).obj (khovanovBracket E Fin.instLinearOrder so)⟩)) ∧
    ∀ F₀ F₁ : Knot.Frame E.toCode, ∃ n : Knot.LinkCobordism F₀.link F₁.link → ℕ,
      (∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
          (S : Knot.LinkCobordism F₀.link F₁.link) (m : Movie E E)
          (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents F₀ J F₁ S →
          (∀ x, (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).map
              ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so)) x =
                (n S : ℤ) • x) ∨
            ∀ x, (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).map
              ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so)) x =
                -((n S : ℤ) • x)) ∧
      (∀ S : Knot.LinkCobordism F₀.link F₁.link,
        ∃ (m : Movie E E) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
          m.toKnot.Represents F₀ J F₁ S) ∧
      ∀ S S' : Knot.LinkCobordism F₀.link F₁.link, S.IsotopicB S' → n S = n S' := by
  classical
  refine ⟨fun so => ⟨nonempty_homology_zero_iso_int E hc hl so, fun i hi =>
    isZero_homology_of_crossingless _ hc _ so i hi⟩, fun F₀ F₁ => ?_⟩
  have hexE : ∀ S : Knot.LinkCobordism F₀.link F₁.link,
      ∃ p : Movie E E × List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z),
        p.1.toKnot.Represents F₀ p.2 F₁ S := by
    obtain ⟨R, Φ, hR, hmov⟩ := hex
    have key : ∀ F : Knot.Frame E.toCode, R E F = E := fun F => by
      have h := congrArg Sigma.fst (hR E F)
      exact OrientedTangleDiagram.eq_of_empty
        ((congrArg (fun Z : Σ P : Diagram.PD, P.Orientation => Z.1.numCrossings) h).trans hc)
        ((congrArg (fun Z : Σ P : Diagram.PD, P.Orientation => Z.1.loops) h).trans hl) hc hl
    intro S
    have gen : ∀ (A B : OrientedTangleDiagram []) (G₀ : Knot.Frame A.toCode)
        (G₁ : Knot.Frame B.toCode), A = E → B = E →
        (⟨A.toCode, G₀⟩ : Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z) = ⟨E.toCode, F₀⟩ →
        (⟨B.toCode, G₁⟩ : Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z) = ⟨E.toCode, F₁⟩ →
        (∀ T : Knot.LinkCobordism G₀.link G₁.link,
          ∃ (m : Movie A B) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
            m.toKnot.Represents G₀ J G₁ T) →
        ∃ p : Movie E E × List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z),
          p.1.toKnot.Represents F₀ p.2 F₁ S := by
      rintro A B G₀ G₁ rfl rfl h₀ h₁ hT
      obtain rfl : G₀ = F₀ := eq_of_heq (Sigma.mk.inj h₀).2
      obtain rfl : G₁ = F₁ := eq_of_heq (Sigma.mk.inj h₁).2
      obtain ⟨m, J, hm⟩ := hT S
      exact ⟨(m, J), hm⟩
    exact gen _ _ _ _ (key F₀) (key F₁) (hR E F₀) (hR E F₁) (hmov E E F₀ F₁)
  let so₀ : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool) :=
    fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  let H : ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
      (m : Movie E E), (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj
        ⟨(toKob 0).obj (khovanovBracket E Fin.instLinearOrder (so E))⟩ ⟶ _ := fun so m =>
    (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).map
      ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so))
  have hsc : ∀ m, ∃ c : ℤ, ∀ x, H so₀ m x = c • x := fun m =>
    exists_forall_hom_eq_zsmul (nonempty_homology_zero_iso_int E hc hl (so₀ E)) _
  choose c hcv using hsc
  have huniv : ∀ so m x, H so m x = c m • x := by
    intro so m x
    have e : H so m = ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))) ⋙
        homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).map
          ((bracketMapReorderIso E (so₀ E) (so E)).inv ≫ m.map so₀ ≫
            (bracketMapReorderIso E (so₀ E) (so E)).hom) :=
      congrArg ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))) ⋙
        homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).map
        (Movie.map_reorder so₀ so m)
    rw [e, Functor.map_comp, Functor.map_comp]
    let r := ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))) ⋙
      homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).mapIso
        (bracketMapReorderIso E (so₀ E) (so E))
    change r.hom (H so₀ m (r.inv x)) = _
    rw [hcv m, map_zsmul]
    exact congrArg (c m • ·) (r.toLinearEquiv.apply_symm_apply x)
  have huniq : ∀ m (d : ℤ), (∀ x, H so₀ m x = d • x) → c m = d := by
    intro m d hd
    obtain ⟨e⟩ := nonempty_homology_zero_iso_int E hc hl (so₀ E)
    have h := congrArg e.toLinearEquiv ((hcv m _).symm.trans (hd (e.toLinearEquiv.symm 1)))
    simpa using! h
  have hinv : ∀ (S S' : Knot.LinkCobordism F₀.link F₁.link) m m' J J',
      S.IsotopicB S' → Knot.Movie.Represents (Movie.toKnot m) F₀ J F₁ S →
        Knot.Movie.Represents (Movie.toKnot m') F₀ J' F₁ S' → (c m).natAbs = (c m').natAbs := by
    intro S S' m m' J J' hS hm hm'
    rcases homology_map_eq_or_eq_neg (hiso so₀ E E F₀ F₁ S S' m m' J J' hS hm hm') with h | h
    · rw [huniq m (c m') fun x => by rw [show H so₀ m = H so₀ m' from h 0]; exact hcv m' x]
    · rw [huniq m (-c m') fun x => by
        rw [show H so₀ m = -H so₀ m' from h 0, neg_zsmul]
        exact congrArg Neg.neg (hcv m' x), Int.natAbs_neg]
  choose p hp using hexE
  refine ⟨fun S => (c (p S).1).natAbs, fun so S m J hm => ?_,
    fun S => ⟨_, _, hp S⟩, fun S S' hS => hinv S S' _ _ _ _ hS (hp S) (hp S')⟩
  have hn := hinv S S m _ J _ (Knot.LinkCobordism.IsotopicB.refl S) hm (hp S)
  rcases Int.natAbs_eq (c m) with h | h
  · refine .inl fun x => (huniv so m x).trans ?_
    rw [h, hn]
  · refine .inr fun x => (huniv so m x).trans ?_
    rw [h, hn, neg_zsmul]

end BarNatan
