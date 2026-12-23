/-
The levels of a smooth point are smooth points, and injections give smooth maps between them.
-/
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.TuplePower
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible

/-!
# Fibre powers of a smooth affine map

For a left fibration `f` that is affine with base changes in a set `S` of maps closed under
composition and containing the invertible ones, the images of the tuples over nonempty finite
sets are so too, and the maps between the corepresenting vertices along injections of index sets
lie in `S`.  For a smooth point of a prestack, its levels are smooth points joined by smooth
maps.

## Main results

* `DerivedGeometry.tuplePower.isAffineMorphismWith_image`
* `DerivedGeometry.tuplePower.mem_of_injective`
* `DerivedGeometry.Prestack.isSmoothPoint_of_edge_image`,
  `DerivedGeometry.Prestack.isSmooth_image_of_injective`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat (IsStronglyInitial IsInvertibleEdge)

noncomputable section

namespace DerivedGeometry

namespace tuplePower

variable {B U Y : SSet.{u}} [Quasicategory B] {q : Y ⟶ B} {S : Set (B _⦋1⦌)}
  (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
  (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
  (hq : leftFibrations q) {f : U ⟶ Y} (hfl : leftFibrations f) {u₀ : U _⦋0⦌}
  (hu₀ : IsStronglyInitial u₀)

include hcomp hinv hq hfl hu₀

/-- **The images of nonempty tuples are affine** with base changes in `S`, if the map is. -/
theorem isAffineMorphismWith_image (hf : IsAffineMorphismWith q S f) (T : FintypeCat.{0})
    [Nonempty T] : IsAffineMorphismWith q S ((image f).app (op T)) := by
  classical
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have hqU : ∀ R : FintypeCat.{0}, Quasicategory ((tuplePower f).obj (op R)) := fun R =>
    have := (leftFibrations_image hfl R).innerFibration
    quasicategory_of_innerFibration (show (tuplePower f).obj (op R) ⟶ Y from (image f).app (op R))
  have := hfl.innerFibration
  have : Quasicategory U := quasicategory_of_innerFibration f
  induction hn : Nat.card T using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  obtain ⟨s⟩ := ‹Nonempty T›
  obtain hT | hT := isEmpty_or_nonempty (others s)
  · have : Subsingleton T := ⟨fun a b => by
      have h : ∀ a : T, a = s := fun a => by
        by_contra ha
        exact hT.elim ⟨a, ha⟩
      rw [h a, h b]⟩
    have := isIso_member (f := f) s
    have hc : IsStronglyInitial ((inv (member f s)).app _ u₀) :=
      (InfinityCat.isStronglyInitial_app_iff_of_isIso (inv (member f s)) u₀).2 hu₀
    refine IsAffineMorphismWith.of_isStronglyInitial hcomp hinv hq hf hfl
      (leftFibrations_image hfl T) hu₀ hc ?_
    rw [← member_comp f s]
    change f.app _ ((member f s).app _ ((inv (member f s)).app _ u₀)) = _
    exact congrArg (f.app _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (member f s)) _) u₀)
  · have hcard : Nat.card (others s) < n :=
      hn ▸ Finite.card_subtype_lt (p := fun a => a ≠ s) (x := s) (by simp)
    have ih' := ih _ hcard (others s) rfl
    have hl := leftFibrations_image hfl (others s)
    have := hqU T
    have h₁ : IsAffineMorphismWith ((image f).app (op (others s)) ≫ q) S
        ((tuplePower f).map (othersHom s).op) :=
      IsAffineMorphismWith.of_isPullback hcomp hinv hq rfl hf (isPullback_member f s) hl
    exact IsAffineMorphismWith.comp hcomp hinv hq
      (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hl hq) rfl h₁ ih'

/-- **Injections of index sets give maps in `S`** between the corepresenting vertices. -/
theorem mem_of_injective (hf : IsAffineMorphismWith q S f) {R T : FintypeCat.{0}} (φ : R ⟶ T)
    (hφ : Function.Injective φ) [Nonempty R] {c : ((tuplePower f).obj (op R)) _⦋0⦌}
    (hc : IsStronglyInitial c) {d : ((tuplePower f).obj (op T)) _⦋0⦌} (hd : IsStronglyInitial d)
    (l : Edge c (((tuplePower f).map φ.op).app _ d)) :
    q.app _ (((image f).app (op R)).app _ l.edge) ∈ S := by
  classical
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  let r := (tuplePower f).map φ.op
  have hqU : ∀ R : FintypeCat.{0}, Quasicategory ((tuplePower f).obj (op R)) := fun R =>
    have := (leftFibrations_image hfl R).innerFibration
    quasicategory_of_innerFibration (show (tuplePower f).obj (op R) ⟶ Y from (image f).app (op R))
  by_cases hb : Function.Bijective φ
  · have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).2 hb
    have h : IsInvertibleEdge l := hc.isInvertibleEdge
      ((InfinityCat.isStronglyInitial_app_iff_of_isIso r d).2 hd) l
    exact hinv _ (h.map ((image f).app (op R) ≫ q))
  let P : FintypeCat.{0} := FintypeCat.of {t : T // ∀ a, φ a ≠ t}
  let O : FintypeCat.{0} := FintypeCat.of PEmpty.{1}
  have : Nonempty P := by
    have : ¬Function.Surjective φ := fun h => hb ⟨hφ, h⟩
    rw [Function.Surjective] at this
    push Not at this
    obtain ⟨t, ht⟩ := this
    exact ⟨⟨t, ht⟩⟩
  have : IsEmpty O := inferInstanceAs (IsEmpty PEmpty.{1})
  have := isIso_image_of_isEmpty f O
  have sq₀ := isPullback f (R := O) (FintypeCat.homMk PEmpty.elim : O ⟶ R)
    (FintypeCat.homMk PEmpty.elim : O ⟶ P) φ (FintypeCat.homMk Subtype.val : P ⟶ T)
    (FintypeCat.hom_ext _ _ fun x => PEmpty.elim x) (fun t => by
      by_cases h : ∃ a, φ a = t
      · exact Or.inl h
      · exact Or.inr ⟨⟨t, fun a ha => h ⟨a, ha⟩⟩, rfl⟩)
    (fun _ _ h => hφ h) (fun _ _ h => Subtype.ext h) (fun a b h => absurd h (b.2 a))
  have sq : IsPullback r ((tuplePower f).map (FintypeCat.homMk Subtype.val : P ⟶ T).op)
      ((image f).app (op R)) ((image f).app (op P)) :=
    sq₀.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso ((image f).app (op O)))
      (by simp [r]) (by simp) (by simp) (by simp)
  obtain ⟨v, e, hv, he⟩ := IsAffineMorphismWith.exists_edge_pullback hcomp hinv hq
    (isAffineMorphismWith_image hcomp hinv hq hfl hu₀ hf P) (leftFibrations_image hfl R) hc
  let t : ((tuplePower f).obj (op T)) _⦋0⦌ := sq.isoPullback.inv.app _ v
  have ht : IsStronglyInitial t :=
    (InfinityCat.isStronglyInitial_app_iff_of_isIso sq.isoPullback.inv v).2 hv
  have hrt : r.app _ t = (pullback.fst ((image f).app (op R)) ((image f).app (op P))).app _ v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.isoPullback_inv_fst _) v
  obtain ⟨m⟩ := ht.nonempty_edge d
  let e' : Edge c (r.app _ t) := e.ofEq rfl hrt.symm
  obtain ⟨s⟩ := hc.nonempty_compStruct e' (m.map r) l
  let s' := s.map ((image f).app (op R) ≫ q)
  have h := hcomp s'.simplex (by rw [s'.d₂]; exact he)
    (by rw [s'.d₀]; exact hinv _ ((ht.isInvertibleEdge hd m).map _ |>.map _))
  rw [s'.d₁] at h
  exact h

end tuplePower

namespace Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {y₀ : Y.points _⦋0⦌}

/-- Smooth maps of algebras compose. -/
theorem isSmooth_δ_one (t : (animatedAlgebras k) _⦋2⦌)
    (h₂ : animatedAlgebras.IsSmooth ((animatedAlgebras k).δ 2 t))
    (h₀ : animatedAlgebras.IsSmooth ((animatedAlgebras k).δ 0 t)) :
    animatedAlgebras.IsSmooth ((animatedAlgebras k).δ 1 t) := by
  let a := (animatedAlgebras k).δ 1 ((animatedAlgebras k).δ 2 t)
  let b := (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 2 t)
  let c := (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 0 t)
  exact animatedAlgebras.IsSmooth.comp
    (e₀₁ := (Edge.mk ((animatedAlgebras k).δ 2 t) rfl rfl : Edge a b))
    (e₁₂ := (Edge.mk ((animatedAlgebras k).δ 0 t)
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm rfl : Edge b c))
    (e₀₂ := (Edge.mk ((animatedAlgebras k).δ 1 t)
      (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm : Edge a c))
    (Edge.CompStruct.mk t rfl rfl rfl) h₂ h₀

/-- Points equivalent to the levels of a smooth point are smooth. -/
theorem isSmoothPoint_of_edge_image (hy : IsSmoothPoint Y y₀) {S : FintypeCat.{0}} [Nonempty S]
    {c : ((tuplePower (InfinityCat.altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).obj (op S)) _⦋0⦌}
    (hc : IsStronglyInitial c) {y : Y.points _⦋0⦌}
    (e : Edge (((tuplePower.image _).app (op S)).app _ c) y) (he : IsInvertibleEdge e) :
    IsSmoothPoint Y y := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations Y.proj := Y.property
  have := hq.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have hfl := InfinityCat.altSlice.leftFibrations_forget (const y₀ : Δ[0] ⟶ Y.points)
  have hu₀ := InfinityCat.HomInitial.isStronglyInitial_identity y₀
  let g : (tuplePower (InfinityCat.altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).obj (op S) ⟶
      Y.points := (tuplePower.image _).app (op S)
  have hl : leftFibrations g := tuplePower.leftFibrations_image hfl S
  have := hl.innerFibration
  have : Quasicategory ((tuplePower (InfinityCat.altSlice.forget
      (const y₀ : Δ[0] ⟶ Y.points))).obj (op S)) :=
    quasicategory_of_innerFibration g
  have : Quasicategory (((Functor.const FintypeCat.{0}ᵒᵖ).obj Y.points).obj (op S)) :=
    ‹Quasicategory Y.points›
  obtain ⟨c', l, hc', hl'⟩ := hl.exists_edge_lift c e
  obtain ⟨I⟩ := hl.isInvertibleEdge_of_map (e := l.edge) (by
    rw [hl']
    exact (InfinityCat.isInvertibleEdge_iff_edge e).1 he)
  have hci : IsStronglyInitial c' := hc.of_invStruct (I.ofEq rfl : l.InvStruct)
  exact IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hq
    (tuplePower.isAffineMorphismWith_image isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge hq hfl hu₀ hy S)
    hl (InfinityCat.altSlice.leftFibrations_forget _) hci
    (InfinityCat.HomInitial.isStronglyInitial_identity y)
    ((SSet.yonedaEquiv_const y).trans hc'.symm)

/-- Injections of index sets give smooth maps between the levels of a smooth point. -/
theorem isSmooth_image_of_injective (hy : IsSmoothPoint Y y₀) {R T : FintypeCat.{0}} (φ : R ⟶ T)
    (hφ : Function.Injective φ) [Nonempty R]
    {c : ((tuplePower (InfinityCat.altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).obj (op R)) _⦋0⦌}
    (hc : IsStronglyInitial c)
    {d : ((tuplePower (InfinityCat.altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).obj (op T)) _⦋0⦌}
    (hd : IsStronglyInitial d)
    (l : Edge c (((tuplePower (InfinityCat.altSlice.forget
      (const y₀ : Δ[0] ⟶ Y.points))).map φ.op).app _ d)) :
    animatedAlgebras.IsSmooth (Y.proj.app _ (((tuplePower.image _).app (op R)).app _ l.edge)) := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations Y.proj := Y.property
  have := hq.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  exact tuplePower.mem_of_injective isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge
    hq (InfinityCat.altSlice.leftFibrations_forget _)
    (InfinityCat.HomInitial.isStronglyInitial_identity y₀) hy φ hφ hc hd l

end Prestack

end DerivedGeometry
