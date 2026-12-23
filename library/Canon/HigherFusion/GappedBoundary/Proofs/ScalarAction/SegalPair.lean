/-
Pairs of cells over two elements, and the endomorphisms of the closed 2-morphisms at the unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ClosedWitness
import Canon.Lemmas.CobordismLow.DimensionOne.DualizableSub
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherFusion.GappedBoundary.CellSeparation

/-!
# Pairs over two elements

In a symmetric monoidal complete 3-fold Segal space `C` the two Segal morphisms at `⟨2⟩` form a
pair span, on 2-morphisms between given ends and on closed 2-morphisms. Over a contractible
source the closed 2-morphisms are those between any two cells of it. Since an element of either
side includes into pairs, folding shows that the endomorphisms of a closed 2-morphism of the unit
commute.

* `HigherFusion.isPairSpan_segal`, `HigherFusion.isPairSpan_twoHomMap`,
  `HigherFusion.isPairSpan_closedGamma`: the pair spans.
* `HigherFusion.full_and_faithful_toClosedTwo`: the comparison with closed 2-morphisms.
* `HigherFusion.closedTwo_comm`: the endomorphisms commute.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

/-- The cells of 2-morphisms of the apex of a pair span between given ends form a pair span. -/
theorem isPairSpan_twoHomMap {P A B : NUpleSimplicialSpace.{0} 3} {α : P ⟶ A} {β : P ⟶ B}
    (h : IsPairSpan α β) {a b : P.Obj} {a' b' : A.Obj} {a'' b'' : B.Obj} (ha : objMap α a = a')
    (hb : objMap α b = b') (ha' : objMap β a = a'') (hb' : objMap β b = b'')
    {f f' : (P.homSpace a b).Obj} {k k' : (A.homSpace a' b').Obj}
    {l l' : (B.homSpace a'' b'').Obj} (hf : objMap (homSpaceMapOfEq α ha hb) f = k)
    (hf' : objMap (homSpaceMapOfEq α ha hb) f' = k')
    (hl : objMap (homSpaceMapOfEq β ha' hb') f = l)
    (hl' : objMap (homSpaceMapOfEq β ha' hb') f' = l') :
    IsPairSpan (twoHomMap α ha hb hf hf') (twoHomMap β ha' hb' hl hl') := by
  subst ha hb ha' hb' hf hf' hl hl'
  simp only [twoHomMap, homSpaceMapOfEq_rfl]
  exact (h.homSpace a b).homSpace f f'

section Contractible

variable {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X) (sU : IsNFoldSegal U)
  (hU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (hX : IsNFoldSegal X)

include sU hU hX

/-- Over a contractible source the map to closed 2-morphisms is a levelwise weak equivalence. -/
theorem isWeakEquivalence_toClosedTwo {e e' : U.Obj} (g g' : (U.homSpace e e').Obj)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((toClosedTwo u g g').app K) := by
  have kU := sU.kanComplex_level
  have kX := hX.kanComplex_level
  have hUh : ∀ K, IsWeakEquivalence (toUnit ((U.homSpace e e').obj K)) := fun K =>
    isWeakEquivalence_toUnit_homSpace_obj kU e e' K.unop (hU _) (hU _)
  exact (isWeakEquivalence_homSpaceToRelHom_app _ g g' (kanComplex_homSpace_obj kU _ _)
    (kanComplex_homSpace_obj kX _ _) hUh K).comp
    (isWeakEquivalence_relHomMap_app _ _ _ (kanComplex_homSpace_obj kU _ _)
      (kanComplex_homSpace_obj kX _ _) (kanComplex_relHom_obj (𝟙 U) kU kU)
      (kanComplex_relHom_obj u kU kX)
      (fun M => isWeakEquivalence_homSpaceToRelHom_app (𝟙 U) e e' kU kU hU M)
      (fun M => isWeakEquivalence_homSpaceToRelHom_app u e e' kU kX hU M) K)

/-- Over a contractible source the 2-morphisms between the images of two 1-morphisms are all the
closed 2-morphisms. -/
theorem full_and_faithful_toClosedTwo {e e' : U.Obj} (g g' : (U.homSpace e e').Obj) :
    (hoCat.map (toClosedTwo u g g')).Full ∧ (hoCat.map (toClosedTwo u g g')).Faithful := by
  have hw := isWeakEquivalence_toClosedTwo u sU hU hX g g'
  have sS := (hX.homSpace (objMap u e) (objMap u e')).homSpace (objMap (homSpaceMap u e e') g)
    (objMap (homSpaceMap u e e') g')
  have sT := CellSeparation.isNFoldSegal_relHom (endsRel u)
    (CellSeparation.isNFoldSegal_relHom (𝟙 U) sU sU)
    (CellSeparation.isNFoldSegal_relHom u sU hX)
  exact CobordismLow.DualLink.full_and_faithful_hoCatMap _
    (CellSeparation.isSegalSpace_zeroSlice sS) (CellSeparation.isSegalSpace_zeroSlice sT)
    fun a b => homSpaceMapOfEq_rfl (toClosedTwo u g g') a b ▸
      isWeakEquivalence_homSpaceMapOfEq_app (toClosedTwo u g g') (x := a) (x' := b) rfl rfl
        sS.kanComplex_level sT.kanComplex_level hw _

/-- Closed 2-morphisms of a contractible space have at most one morphism between them. -/
theorem subsingleton_hom_closedTwo (cX : ∀ M, IsWeakEquivalence (toUnit (X.obj M)))
    (s t : hoCat (closedTwo u)) : Subsingleton (s ⟶ t) := by
  have kU := sU.kanComplex_level
  have sR := CellSeparation.isNFoldSegal_relHom (𝟙 U) sU sU
  have sRu := CellSeparation.isNFoldSegal_relHom u sU hX
  exact CellSeparation.subsingleton_hom_of_contractible
    (CellSeparation.isNFoldSegal_relHom (endsRel u) sR sRu)
    (isWeakEquivalence_toUnit_relHom (endsRel u) (isWeakEquivalence_toUnit_relHom (𝟙 U) hU kU kU hU)
      sR.kanComplex_level sRu.kanComplex_level
      (isWeakEquivalence_toUnit_relHom u hU kU hX.kanComplex_level cX)) s t

omit hX in
/-- The 2-morphisms of a contractible space, ends up to paths, have one morphism between any
two. -/
theorem subsingleton_hom_closedTwoZero (s t : hoCat (closedTwoZero U)) : Subsingleton (s ⟶ t) :=
  have kU := sU.kanComplex_level
  have sR := CellSeparation.isNFoldSegal_relHom (𝟙 U) sU sU
  have hR := isWeakEquivalence_toUnit_relHom (𝟙 U) hU kU kU hU
  CellSeparation.subsingleton_hom_of_contractible
    (CellSeparation.isNFoldSegal_relHom (𝟙 (relHom (𝟙 U))) sR sR)
    (isWeakEquivalence_toUnit_relHom _ hR sR.kanComplex_level sR.kanComplex_level hR) s t

omit hX in
/-- Any two 2-morphisms of a contractible space are isomorphic, ends up to paths. -/
theorem nonempty_iso_closedTwoZero (s t : hoCat (closedTwoZero U)) : Nonempty (s ≅ t) := by
  have kU := sU.kanComplex_level
  have sR := CellSeparation.isNFoldSegal_relHom (𝟙 U) sU sU
  have hR := isWeakEquivalence_toUnit_relHom (𝟙 U) hU kU kU hU
  exact nonempty_iso_of_contractible (n := 0) (V := closedTwoZero U)
    (CellSeparation.isNFoldSegal_relHom (𝟙 (relHom (𝟙 U))) sR sR)
    (isWeakEquivalence_toUnit_relHom (n := 1) (𝟙 (relHom (𝟙 U))) hR sR.kanComplex_level
      sR.kanComplex_level hR) s t

end Contractible

/-- If two sections of the legs of a jointly faithful pair, with trivial other leg, are sections
of a third functor and agree at an object, the endomorphisms of the object commute. -/
theorem comm_of_pair {K S : Type*} [Category K] [Category S] (p q m : K ⥤ S)
    [(p.prod' q).Faithful] (i j : S ⥤ K) (him : i ⋙ m ≅ 𝟭 S) (hjm : j ⋙ m ≅ 𝟭 S) {X : S}
    (e : i.obj X ≅ j.obj X) (hi : ∀ f : X ⟶ X, q.map (i.map f) = 𝟙 _)
    (hj : ∀ f : X ⟶ X, p.map (j.map f) = 𝟙 _) (φ ψ : X ⟶ X) : φ ≫ ψ = ψ ≫ φ := by
  have key : ∀ f g : X ⟶ X,
      i.map f ≫ e.hom ≫ j.map g ≫ e.inv = (e.hom ≫ j.map g ≫ e.inv) ≫ i.map f := fun f g => by
    apply (p.prod' q).map_injective
    refine Prod.ext ?_ ?_
    · change p.map _ = p.map _
      simp [hj]
    · change q.map _ = q.map _
      simp [hi]
  let c : X ≅ X := (him.app X).symm ≪≫ m.mapIso e ≪≫ hjm.app X
  have h := congrArg m.map (key φ (c.inv ≫ ψ ≫ c.hom))
  have ni : ∀ f : X ⟶ X, m.map (i.map f) = him.hom.app X ≫ f ≫ him.inv.app X := fun f => by
    have n := him.hom.naturality f
    dsimp at n
    simp [← reassoc_of% n]
  have nj : ∀ f : X ⟶ X, m.map (j.map f) = hjm.hom.app X ≫ f ≫ hjm.inv.app X := fun f => by
    have n := hjm.hom.naturality f
    dsimp at n
    simp [← reassoc_of% n]
  simp only [Functor.map_comp, ni, nj] at h
  rw [← cancel_epi (him.hom.app X), ← cancel_mono (him.inv.app X)]
  simpa [c, ← Functor.map_comp_assoc, ← Functor.map_comp] using h

/-- The morphism `⟨1⟩ ⟶ ⟨2⟩` of `Γ` onto the first element. -/
def inclFirst : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun ![1]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The map from the closed 2-morphisms of `C⟨m⟩` at the unit induced by a morphism of `Γ`. -/
def closedGamma (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) {m m' : SegalGamma} (g : m ⟶ m') :
    closedTwo (C.map (SegalGamma.unitHom m)) ⟶ closedTwo (C.map (SegalGamma.unitHom m')) :=
  closedTwoMap (𝟙 _) (C.map g)
    (by rw [← C.map_comp, Category.id_comp]; exact congrArg C.map (SegalGamma.hom_zero_ext _ _))

/-- The maps of closed 2-morphisms induced by morphisms of `Γ` compose. -/
theorem closedGamma_comp {m m' m'' : SegalGamma} (g : m ⟶ m') (g' : m' ⟶ m'') :
    closedGamma C g ≫ closedGamma C g' = closedGamma C (g ≫ g') := by
  unfold closedGamma closedTwoMap
  refine (relHomMap_comp _ _ _ _ _ _).symm.trans (relHomMap_congr _ ?_ ?_) <;>
    refine (relHomMap_comp _ _ _ _ _ _).symm.trans (relHomMap_congr _ ?_ ?_) <;> simp

/-- An identity of `Γ` induces the identity. -/
theorem closedGamma_eq_id {m : SegalGamma} {g : m ⟶ m} (hg : g = 𝟙 m) :
    closedGamma C g = 𝟙 _ := by
  subst hg
  unfold closedGamma closedTwoMap
  refine (relHomMap_congr _ ?_ ?_).trans (relHomMap_id _) <;>
    refine (relHomMap_congr _ ?_ ?_).trans (relHomMap_id _) <;> simp

/-- The closed 2-morphisms of the unit go to those of the unit. -/
theorem closedTwoUnit_comp_closedGamma {m m' : SegalGamma} (g : m ⟶ m') :
    closedTwoUnit (C.map (SegalGamma.unitHom m)) ≫ closedGamma C g =
      closedTwoUnit (C.map (SegalGamma.unitHom m')) := by
  unfold closedGamma closedTwoMap closedTwoUnit
  refine (relHomMap_comp _ _ _ _ _ _).symm.trans (relHomMap_congr _ ?_ ?_)
  · rw [Category.id_comp]
    exact (relHomMap_congr _ rfl rfl).trans (relHomMap_id _)
  · refine (relHomMap_comp _ _ _ _ _ _).symm.trans (relHomMap_congr _ (by simp) ?_)
    rw [← C.map_comp]
    exact congrArg C.map (SegalGamma.hom_zero_ext _ _)

variable (hC : IsSymmetricMonoidalComplete C)

include hC

/-- The value at `⟨0⟩` has an object. -/
theorem nonempty_obj_zero : Nonempty (C.obj (0 : ℕ)).Obj := by
  obtain ⟨c, -⟩ := (hC.1.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex 3))).bijective_mapπ₀.2
    (SSet.π₀.mk ((toUnit (Δ[0] : SSet.{0})).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨x, -⟩ := c.mk_surjective
  exact ⟨x⟩

/-- The two Segal morphisms at `⟨2⟩` form a pair span. -/
theorem isPairSpan_segal : IsPairSpan (C.map (SegalGamma.segalMorphism 2 0))
    (C.map (SegalGamma.segalMorphism 2 1)) := by
  refine ⟨(hC.2 (2 : ℕ)).1, hC.2 (1 : ℕ), hC.2 (1 : ℕ), fun K => ?_⟩
  let A := (C.obj (1 : ℕ)).obj K
  have : IsIso (lift (Limits.Pi.π (fun _ : Fin 2 => A) 0) (Limits.Pi.π _ 1)) :=
    ⟨Limits.Pi.lift fun i => ![fst A A, snd A A] i,
      Limits.Pi.hom_ext _ _ fun i => by fin_cases i <;> simp, by ext : 1 <;> simp⟩
  have h := (hC.1.2 2 K).comp
    (isWeakEquivalence_of_isIso (lift (Limits.Pi.π (fun _ : Fin 2 => A) 0) (Limits.Pi.π _ 1)))
  rwa [comp_lift, Limits.Pi.lift_π, Limits.Pi.lift_π] at h

/-- On closed 2-morphisms at the unit the two Segal morphisms form a pair span. -/
theorem isPairSpan_closedGamma : IsPairSpan (closedGamma C (SegalGamma.segalMorphism 2 0))
    (closedGamma C (SegalGamma.segalMorphism 2 1)) := by
  obtain ⟨e⟩ := nonempty_obj_zero hC
  have s0 := (hC.2 (0 : ℕ)).1
  have c0 := hC.1.isWeakEquivalence_toUnit_obj_zero
  have k0 := s0.kanComplex_level
  have h := isPairSpan_relHomMap (n := 1) (isPairSpan_segal hC)
    (v := C.map (SegalGamma.unitHom (2 : ℕ))) (a := C.map (SegalGamma.unitHom (1 : ℕ)))
    (b := C.map (SegalGamma.unitHom (1 : ℕ))) (𝟙 _) (𝟙 _)
    (by rw [← C.map_comp, Category.id_comp]; exact congrArg C.map (SegalGamma.hom_zero_ext _ _))
    (by rw [← C.map_comp, Category.id_comp]; exact congrArg C.map (SegalGamma.hom_zero_ext _ _))
    s0 k0 k0 c0 c0 c0 e
  have sR := CellSeparation.isNFoldSegal_relHom (𝟙 (C.obj (0 : ℕ))) s0 s0
  have hR := isWeakEquivalence_toUnit_relHom (𝟙 (C.obj (0 : ℕ))) c0 k0 k0 c0
  unfold closedGamma closedTwoMap
  exact isPairSpan_relHomMap (n := 0) (v := endsRel (C.map (SegalGamma.unitHom (2 : ℕ))))
    (a := endsRel (C.map (SegalGamma.unitHom (1 : ℕ))))
    (b := endsRel (C.map (SegalGamma.unitHom (1 : ℕ)))) h
    (relHomMap (𝟙 _) (𝟙 _) (by simp)) (relHomMap (𝟙 _) (𝟙 _) (by simp)) _ _
    sR sR.kanComplex_level sR.kanComplex_level hR hR hR
    (objMap (toRelId (C.obj (0 : ℕ)) e e) ((C.obj (0 : ℕ)).idHom e))

/-- The endomorphisms of a closed 2-morphism of the unit commute. -/
theorem closedTwo_comm {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}
    {z : hoCat (closedTwoZero (C.obj (0 : ℕ)))}
    (i : (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).obj z ≅ a)
    (φ ψ : a ⟶ a) : φ ≫ ψ = ψ ≫ φ := by
  have := (isPairSpan_closedGamma hC).isEquivalence
  let U₁ := hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))
  have hcomp : ∀ {m : SegalGamma} (g : @Quiver.Hom SegalGamma _ (1 : ℕ) m),
      (hoCat.map (closedGamma C g)).obj (U₁.obj z) =
        (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom m)))).obj z := fun {m} g => by
    have e := hoCat.map_comp (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))
      (closedGamma C g)
    rw [closedTwoUnit_comp_closedGamma g] at e
    exact (Functor.congr_obj e z).symm
  have triv : ∀ (g : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ))
      (β : Fin 2) (_ : g ≫ SegalGamma.segalMorphism 2 β =
        toZeroHom ≫ SegalGamma.unitHom (1 : ℕ)) (f : U₁.obj z ⟶ U₁.obj z),
      (hoCat.map (closedGamma C (SegalGamma.segalMorphism 2 β))).map
        ((hoCat.map (closedGamma C g)).map f) = 𝟙 _ := by
    intro g β hg f
    have hfun : hoCat.map (closedGamma C g) ⋙
        hoCat.map (closedGamma C (SegalGamma.segalMorphism 2 β)) =
          hoCat.map (closedGamma C toZeroHom) ⋙
            hoCat.map (closedGamma C (SegalGamma.unitHom (1 : ℕ))) := by
      rw [← hoCat.map_comp, ← hoCat.map_comp, closedGamma_comp, closedGamma_comp, hg]
    have e := Functor.congr_hom hfun f
    simp only [Functor.comp_map] at e
    rw [(subsingleton_hom_closedTwo (C.map (SegalGamma.unitHom (0 : ℕ))) (hC.2 _).1
      hC.1.isWeakEquivalence_toUnit_obj_zero (hC.2 _).1
          hC.1.isWeakEquivalence_toUnit_obj_zero _ _).elim
        ((hoCat.map (closedGamma C toZeroHom)).map f) (𝟙 _)] at e
    simp [e]
  have key : ∀ f g : U₁.obj z ⟶ U₁.obj z, f ≫ g = g ≫ f :=
    comm_of_pair (hoCat.map (closedGamma C (SegalGamma.segalMorphism 2 0)))
      (hoCat.map (closedGamma C (SegalGamma.segalMorphism 2 1)))
      (hoCat.map (closedGamma C foldMorphism)) (hoCat.map (closedGamma C inclFirst))
      (hoCat.map (closedGamma C inclSecond))
      (hoCatCompIso ((closedGamma_comp _ _).trans
        (closedGamma_eq_id (SegalGamma.hom_ext (by decide)))))
      (hoCatCompIso ((closedGamma_comp _ _).trans (closedGamma_eq_id inclSecond_comp_foldMorphism)))
      (eqToIso ((hcomp inclFirst).trans (hcomp inclSecond).symm))
      (fun f => triv inclFirst 1 (SegalGamma.hom_ext (by decide)) f)
      (fun f => triv inclSecond 0 inclSecond_comp_segalMorphism_zero f)
  have h := key (i.hom ≫ φ ≫ i.inv) (i.hom ≫ ψ ≫ i.inv)
  simpa using h

end HigherFusion
