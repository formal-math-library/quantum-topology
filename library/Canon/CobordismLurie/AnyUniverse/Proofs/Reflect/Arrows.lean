import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Spaces
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.PathArrow
import Canon.HigherCat.CompleteSegalSpace

/-!
# Arrows of a simplicial space of a larger universe with small sets of simplices

The arrows of the homotopy category of a lifted simplicial space are the lifted arrows, with the
same composition.  Hence the lift reflects invertibility, the Segal condition and completeness.

## Main results

* `CobordismLurie.AnyUniverse.bijective_uliftArrow`
* `CobordismLurie.AnyUniverse.isComposite_uliftArrow_iff`
* `CobordismLurie.AnyUniverse.isCompleteSegalSpace_of_uliftFunctor`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

section Components

/-- A component of a small simplicial set, as a component of its lift. -/
def uliftπ₀ {K : SSet.{0}} : SSet.π₀ K → SSet.π₀ (SSet.uliftFunctor.{u}.obj K) :=
  SSet.π₀.lift (fun x ↦ SSet.π₀.mk (ULift.up x : (SSet.uliftFunctor.{u}.obj K) _⦋0⦌))
    fun _ _ e ↦ SSet.π₀.sound (SSet.Edge.mk ⟨e.edge⟩ (congrArg ULift.up e.src_eq)
      (congrArg ULift.up e.tgt_eq))

/-- The components of a lift are the lifted components. -/
theorem bijective_uliftπ₀ (K : SSet.{0}) : Function.Bijective (uliftπ₀.{u} (K := K)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨SSet.π₀.lift (fun x ↦ SSet.π₀.mk x.down)
    fun _ _ e ↦ SSet.π₀.sound (SSet.Edge.mk e.edge.down (congrArg ULift.down e.src_eq)
      (congrArg ULift.down e.tgt_eq)), fun x ↦ ?_, fun x ↦ ?_⟩ <;> induction x <;> rfl

/-- An isomorphism out of a lift is bijective on components. -/
theorem bijective_mapπ₀_uliftπ₀ {K : SSet.{0}} {L : SSet.{u}}
    (t : SSet.uliftFunctor.{u}.obj K ⟶ L) [IsIso t] :
    Function.Bijective fun x ↦ SSet.mapπ₀ t (uliftπ₀ x) :=
  (Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ (inv t),
    fun x ↦ (SSet.mapπ₀_comp_apply t (inv t) x).symm.trans
      (by rw [IsIso.hom_inv_id, SSet.mapπ₀_id_apply]),
    fun x ↦ (SSet.mapπ₀_comp_apply (inv t) t x).symm.trans
      (by rw [IsIso.inv_hom_id, SSet.mapπ₀_id_apply])⟩).comp
    (bijective_uliftπ₀ K)

end Components

section Fibres

variable {X Y Z X' Y' Z' : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
  {A B C A' B' C' : SSet.{u}} {p : A ⟶ C} {q : B ⟶ C} {p' : A' ⟶ C'} {q' : B' ⟶ C'}

/-- A map of cospans out of a lifted cospan, on homotopy fibre products. -/
def hoPullbackUliftTo (α : SSet.uliftFunctor.{u}.obj X ⟶ A) (β : SSet.uliftFunctor.{u}.obj Y ⟶ B)
    (γ : SSet.uliftFunctor.{u}.obj Z ⟶ C) (hf : SSet.uliftFunctor.{u}.map f ≫ γ = α ≫ p)
    (hg : SSet.uliftFunctor.{u}.map g ≫ γ = β ≫ q) :
    SSet.uliftFunctor.{u}.obj (hoPullback f g) ⟶ hoPullback p q :=
  hoPullbackUlift f g ≫ hoPullback.map α β γ hf hg

/-- An isomorphism of cospans out of a lifted cospan gives one of homotopy fibre products. -/
theorem isIso_hoPullbackUliftTo (α : SSet.uliftFunctor.{u}.obj X ⟶ A)
    (β : SSet.uliftFunctor.{u}.obj Y ⟶ B) (γ : SSet.uliftFunctor.{u}.obj Z ⟶ C) [IsIso α]
    [IsIso β] [IsIso γ] (hf : SSet.uliftFunctor.{u}.map f ≫ γ = α ≫ p)
    (hg : SSet.uliftFunctor.{u}.map g ≫ γ = β ≫ q) :
    IsIso (hoPullbackUliftTo α β γ hf hg) :=
  have := isIso_hoPullbackUlift.{u} f g
  have := hoPullback.isIso_map α β γ hf hg
  inferInstanceAs (IsIso (_ ≫ _))

/-- The maps out of lifted homotopy fibre products are natural. -/
theorem map_hoPullbackUliftTo {α : SSet.uliftFunctor.{u}.obj X ⟶ A}
    {β : SSet.uliftFunctor.{u}.obj Y ⟶ B} {γ : SSet.uliftFunctor.{u}.obj Z ⟶ C}
    {hf : SSet.uliftFunctor.{u}.map f ≫ γ = α ≫ p} {hg : SSet.uliftFunctor.{u}.map g ≫ γ = β ≫ q}
    {α' : SSet.uliftFunctor.{u}.obj X' ⟶ A'} {β' : SSet.uliftFunctor.{u}.obj Y' ⟶ B'}
    {γ' : SSet.uliftFunctor.{u}.obj Z' ⟶ C'} {hf' : SSet.uliftFunctor.{u}.map f' ≫ γ' = α' ≫ p'}
    {hg' : SSet.uliftFunctor.{u}.map g' ≫ γ' = β' ≫ q'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} {ha : f ≫ c = a ≫ f'} {hb : g ≫ c = b ≫ g'}
    {a' : A ⟶ A'} {b' : B ⟶ B'} {c' : C ⟶ C'} {ha' : p ≫ c' = a' ≫ p'} {hb' : q ≫ c' = b' ≫ q'}
    (e₁ : SSet.uliftFunctor.{u}.map a ≫ α' = α ≫ a')
    (e₂ : SSet.uliftFunctor.{u}.map b ≫ β' = β ≫ b')
    (e₃ : SSet.uliftFunctor.{u}.map c ≫ γ' = γ ≫ c') :
    SSet.uliftFunctor.{u}.map (hoPullback.map a b c ha hb) ≫
        hoPullbackUliftTo α' β' γ' hf' hg' =
      hoPullbackUliftTo α β γ hf hg ≫ hoPullback.map a' b' c' ha' hb' := by
  rw [hoPullbackUliftTo, hoPullbackUliftTo, map_hoPullbackUlift_assoc, Category.assoc,
    hoPullback.map_comp, hoPullback.map_comp]
  exact congrArg (hoPullbackUlift f g ≫ ·) (hoPullback.map_congr _ _ e₁ e₂ e₃)

end Fibres

variable {X X' : SimplicialObject SSet.{0}}

variable (X) in
/-- The lifted space of arrows is the space of arrows of the lift. -/
def mapSpaceUlift (x y : (X _⦋0⦌) _⦋0⦌) :
    SSet.uliftFunctor.{u}.obj (mapSpace X x y) ⟶
      mapSpace (X ⋙ SSet.uliftFunctor.{u}) (ULift.up x) (ULift.up y) :=
  hoPullbackUliftTo (𝟙 _) (SSet.stdSimplexUliftIso 0).hom (SSet.tensorUliftIso _ _).hom
    (by ext : 1 <;> rfl) (by ext : 1 <;> rfl)

variable (X) in
/-- The lifted space of composition witnesses is that of the lift. -/
def compSpaceUlift (x y z : (X _⦋0⦌) _⦋0⦌) :
    SSet.uliftFunctor.{u}.obj (compSpace X x y z) ⟶
      compSpace (X ⋙ SSet.uliftFunctor.{u}) (ULift.up x) (ULift.up y) (ULift.up z) :=
  hoPullbackUliftTo (𝟙 _) (SSet.stdSimplexUliftIso 0).hom
    ((SSet.tensorUliftIso _ _).hom ≫ (𝟙 _ ⊗ₘ (SSet.tensorUliftIso _ _).hom))
    (by ext : 1 <;> [rfl; (ext : 1 <;> rfl)]) (by ext : 1 <;> [rfl; (ext : 1 <;> rfl)])

/-- The comparison of spaces of arrows is an isomorphism. -/
instance isIso_mapSpaceUlift (x y : (X _⦋0⦌) _⦋0⦌) : IsIso (mapSpaceUlift.{u} X x y) :=
  isIso_hoPullbackUliftTo _ _ _ _ _

/-- The comparison of spaces of composition witnesses is an isomorphism. -/
instance isIso_compSpaceUlift (x y z : (X _⦋0⦌) _⦋0⦌) : IsIso (compSpaceUlift.{u} X x y z) :=
  isIso_hoPullbackUliftTo _ _ _ _ _

/-- An arrow of the homotopy category of a small simplicial space, as one of the lift. -/
def uliftArrow (v : HoArrow X) : HoArrow (X ⋙ SSet.uliftFunctor.{u}) :=
  ⟨ULift.up v.1, ULift.up v.2.1, SSet.mapπ₀ (mapSpaceUlift X v.1 v.2.1) (uliftπ₀ v.2.2)⟩

/-- The arrows of the lift are the lifted arrows. -/
theorem bijective_uliftArrow : Function.Bijective (uliftArrow.{u} (X := X)) := by
  refine ⟨fun v w h ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨x, y, c⟩ := v
    obtain ⟨x', y', c'⟩ := w
    obtain rfl : x = x' := congrArg ULift.down (congrArg HoArrow.src h)
    obtain rfl : y = y' := congrArg ULift.down (congrArg HoArrow.tgt h)
    obtain rfl : c = c' := (bijective_mapπ₀_uliftπ₀ (mapSpaceUlift.{u} X x y)).1
      (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
    rfl
  · obtain ⟨⟨x⟩, ⟨y⟩, c⟩ := v
    obtain ⟨c', hc⟩ := (bijective_mapπ₀_uliftπ₀ (mapSpaceUlift.{u} X x y)).2 c
    exact ⟨⟨x, y, c'⟩, Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq hc)))⟩

/-- The lifted spaces of arrows are natural in the simplicial space. -/
theorem map_mapSpaceUlift (φ : X ⟶ X') (x y : (X _⦋0⦌) _⦋0⦌) :
    SSet.uliftFunctor.{u}.map (mapSpace.map φ x y) ≫ mapSpaceUlift X' _ _ =
      mapSpaceUlift X x y ≫
        mapSpace.map (Functor.whiskerRight φ SSet.uliftFunctor.{u}) (ULift.up x) (ULift.up y) :=
  map_hoPullbackUliftTo (by rfl) (by rfl) (by ext : 1 <;> rfl)

/-- Lifting arrows commutes with maps of simplicial spaces. -/
theorem uliftArrow_map (φ : X ⟶ X') (v : HoArrow X) :
    uliftArrow.{u} (v.map φ) =
      (uliftArrow v).map (Functor.whiskerRight φ SSet.uliftFunctor.{u}) := by
  obtain ⟨x, y, c⟩ := v
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (congr_app (map_mapSpaceUlift φ x y) (op ⦋0⦌))
      (⟨q⟩ : (SSet.uliftFunctor.{u}.obj (mapSpace X x y)) _⦋0⦌))))))

/-- Lifting arrows carries the arrow of an edge to that of the lifted edge. -/
theorem uliftArrow_ofEdge (e : (X _⦋1⦌) _⦋0⦌) :
    uliftArrow.{u} (HoArrow.ofEdge e) =
      HoArrow.ofEdge (X := X ⋙ SSet.uliftFunctor.{u}) (ULift.up e) := by
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (congrArg SSet.π₀.mk ?_))))
  refine Eq.trans (b := SSet.yonedaEquiv ((SSet.stdSimplexUliftIso.{u} 0).inv ≫
    SSet.uliftFunctor.{u}.map (hoPullback.lift (mapSpace.ofEdge_comm X e)) ≫
      mapSpaceUlift X _ _)) rfl ?_
  refine congrArg SSet.yonedaEquiv ?_
  rw [mapSpaceUlift, hoPullbackUliftTo]
  refine (congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (map_lift_hoPullbackUlift _))).trans (hoPullback.lift_map _ _ _ _ _ _))).trans
      ((hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ rfl ?_))
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Lifting arrows carries identities to identities. -/
theorem uliftArrow_id (x : (X _⦋0⦌) _⦋0⦌) :
    uliftArrow.{u} (HoArrow.id x) =
      HoArrow.id (X := X ⋙ SSet.uliftFunctor.{u}) (ULift.up x) :=
  (congrArg uliftArrow (HoArrow.id_eq_ofEdge x)).trans
    ((uliftArrow_ofEdge _).trans (HoArrow.id_eq_ofEdge (X := X ⋙ SSet.uliftFunctor.{u}) _).symm)

/-- A side of a lifted composition witness, on components. -/
private theorem mk_side_compSpaceUlift {K L : SSet.{0}} {K' L' : SSet.{u}} {s : K ⟶ L}
    {s' : K' ⟶ L'} {t : SSet.uliftFunctor.{u}.obj K ⟶ K'} {t' : SSet.uliftFunctor.{u}.obj L ⟶ L'}
    (w : SSet.uliftFunctor.{u}.map s ≫ t' = t ≫ s') (a : K _⦋0⦌) :
    SSet.π₀.mk (s'.app (op ⦋0⦌) (t.app (op ⦋0⦌) (⟨a⟩ : (SSet.uliftFunctor.{u}.obj K) _⦋0⦌))) =
      SSet.mapπ₀ t' (uliftπ₀ (SSet.π₀.mk (s.app (op ⦋0⦌) a))) :=
  congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (congr_app w (op ⦋0⦌))
    (⟨a⟩ : (SSet.uliftFunctor.{u}.obj K) _⦋0⦌)).symm

/-- The sides of the lifted composition witnesses. -/
theorem map_side_compSpaceUlift (x y z : (X _⦋0⦌) _⦋0⦌) :
    SSet.uliftFunctor.{u}.map (compSpace.first X x y z) ≫ mapSpaceUlift X x y =
        compSpaceUlift X x y z ≫ compSpace.first (X ⋙ SSet.uliftFunctor.{u}) _ _ _ ∧
      SSet.uliftFunctor.{u}.map (compSpace.second X x y z) ≫ mapSpaceUlift X y z =
        compSpaceUlift X x y z ≫ compSpace.second (X ⋙ SSet.uliftFunctor.{u}) _ _ _ ∧
      SSet.uliftFunctor.{u}.map (compSpace.composite X x y z) ≫ mapSpaceUlift X x z =
        compSpaceUlift X x y z ≫ compSpace.composite (X ⋙ SSet.uliftFunctor.{u}) _ _ _ :=
  ⟨map_hoPullbackUliftTo (by rfl) (by rfl) (by ext : 1 <;> rfl),
    map_hoPullbackUliftTo (by rfl) (by rfl) (by ext : 1 <;> rfl),
    map_hoPullbackUliftTo (by rfl) (by rfl) (by ext : 1 <;> rfl)⟩

/-- Composition of the lifted arrows is composition of the arrows. -/
theorem isComposite_uliftArrow_iff (a b c : HoArrow X) :
    HoArrow.IsComposite (uliftArrow.{u} a) (uliftArrow b) (uliftArrow c) ↔
      HoArrow.IsComposite a b c := by
  constructor
  · rintro ⟨⟨x⟩, ⟨y⟩, ⟨z⟩, a', b', c', ⟨t, h₁, h₂, h₃⟩, ha, hb, hc⟩
    obtain ⟨⟨s⟩, rfl⟩ := ((isIso_iff_bijective
      ((compSpaceUlift.{u} X x y z).app (op ⦋0⦌))).1 inferInstance).2 t
    obtain ⟨w₁, w₂, w₃⟩ := map_side_compSpaceUlift.{u} x y z
    refine ⟨x, y, z, _, _, _, ⟨s, rfl, rfl, rfl⟩, bijective_uliftArrow.1 (ha.trans ?_),
      bijective_uliftArrow.1 (hb.trans ?_), bijective_uliftArrow.1 (hc.trans ?_)⟩
    · exact congrArg (fun t ↦ (⟨_, _, t⟩ : HoArrow _))
        (h₁.symm.trans (mk_side_compSpaceUlift w₁ s))
    · exact congrArg (fun t ↦ (⟨_, _, t⟩ : HoArrow _))
        (h₂.symm.trans (mk_side_compSpaceUlift w₂ s))
    · exact congrArg (fun t ↦ (⟨_, _, t⟩ : HoArrow _))
        (h₃.symm.trans (mk_side_compSpaceUlift w₃ s))
  · rintro ⟨x, y, z, a', b', c', ⟨s, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    obtain ⟨w₁, w₂, w₃⟩ := map_side_compSpaceUlift.{u} x y z
    exact ⟨_, _, _, _, _, _, ⟨(compSpaceUlift X x y z).app (op ⦋0⦌) (ULift.up s),
      mk_side_compSpaceUlift w₁ s, mk_side_compSpaceUlift w₂ s, mk_side_compSpaceUlift w₃ s⟩,
      rfl, rfl, rfl⟩

/-- Invertibility of the lifted arrows is invertibility of the arrows. -/
theorem isIso_uliftArrow_iff (v : HoArrow X) : (uliftArrow.{u} v).IsIso ↔ v.IsIso := by
  unfold HoArrow.IsIso
  rw [bijective_uliftArrow.2.exists, bijective_uliftArrow.2.exists,
    show HoArrow.id (uliftArrow.{u} v).src = uliftArrow (HoArrow.id v.src) from
      (uliftArrow_id v.src).symm,
    show HoArrow.id (uliftArrow.{u} v).tgt = uliftArrow (HoArrow.id v.tgt) from
      (uliftArrow_id v.tgt).symm]
  simp only [isComposite_uliftArrow_iff]

/-- An edge of a small simplicial space is invertible exactly when its lift is. -/
theorem isInvertible_ulift_iff (e : (X _⦋1⦌) _⦋0⦌) :
    IsInvertible (X ⋙ SSet.uliftFunctor.{u}) (ULift.up e) ↔ IsInvertible X e := by
  refine (HoArrow.isIso_ofEdge_iff (X := X ⋙ SSet.uliftFunctor.{u}) _).symm.trans ?_
  refine (iff_of_eq (congrArg HoArrow.IsIso (uliftArrow_ofEdge e).symm)).trans ?_
  exact (isIso_uliftArrow_iff _).trans (HoArrow.isIso_ofEdge_iff e)

variable (X) in
/-- The lifted space of invertible arrows is that of the lift. -/
def invSpaceUliftIso : SSet.uliftFunctor.{u}.obj (invSpace X : SSet.{0}) ≅
    (invSpace (X ⋙ SSet.uliftFunctor.{u}) : SSet.{u}) :=
  SSet.uliftSubcomplexIso (X' := (X ⋙ SSet.uliftFunctor.{u}) _⦋1⦌) (Iso.refl _) (invSpace X)
    (invSpace (X ⋙ SSet.uliftFunctor.{u})) fun _ _ ↦
      forall_congr' fun _ ↦ (isInvertible_ulift_iff _).symm

/-- The lift to a larger universe reflects the Segal condition. -/
theorem isSegalSpace_of_uliftFunctor (hX : ∀ n, SSet.KanComplex (X _⦋n⦌))
    (h : IsSegalSpace (X ⋙ SSet.uliftFunctor.{u})) : IsSegalSpace X :=
  ⟨hX, fun m n ↦
    have := hX m
    have := hX n
    have := hX 0
    isHomotopyPullback_of_uliftFunctor.{u} (h.2 m n)⟩

/-- The lift to a larger universe reflects completeness. -/
theorem isCompleteSegalSpace_of_uliftFunctor (hX : ∀ n, SSet.KanComplex (X _⦋n⦌))
    (h : IsCompleteSegalSpace (X ⋙ SSet.uliftFunctor.{u})) : IsCompleteSegalSpace X := by
  refine ⟨isSegalSpace_of_uliftFunctor hX h.1, isWeakEquivalence_of_uliftFunctor_map.{u}
    (IsWeakEquivalence.of_comp_right (g := (invSpaceUliftIso X).hom)
      (isWeakEquivalence_of_isIso _) ?_)⟩
  rw [show SSet.uliftFunctor.{u}.map (toInvSpace X) ≫ (invSpaceUliftIso X).hom =
    toInvSpace (X ⋙ SSet.uliftFunctor.{u}) from rfl]
  exact h.2

/-- The lift to a larger universe keeps the Segal condition. -/
theorem isSegalSpace_uliftFunctor (h : IsSegalSpace X) :
    IsSegalSpace (X ⋙ SSet.uliftFunctor.{u}) :=
  ⟨fun n ↦ have := h.1 n; CobordismGeneral.Localisation.kanComplex_ulift.{u} _, fun m n ↦
    have := h.1 m
    have := h.1 n
    have := h.1 0
    isHomotopyPullback_uliftFunctor.{u} (h.2 m n)⟩

/-- The lift to a larger universe keeps completeness. -/
theorem isCompleteSegalSpace_uliftFunctor (h : IsCompleteSegalSpace X) :
    IsCompleteSegalSpace (X ⋙ SSet.uliftFunctor.{u}) := by
  refine ⟨isSegalSpace_uliftFunctor h.1, ?_⟩
  rw [show toInvSpace (X ⋙ SSet.uliftFunctor.{u}) =
    SSet.uliftFunctor.{u}.map (toInvSpace X) ≫ (invSpaceUliftIso X).hom from rfl]
  exact (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map h.2).comp
    (isWeakEquivalence_of_isIso _)

end CobordismLurie.AnyUniverse

end
