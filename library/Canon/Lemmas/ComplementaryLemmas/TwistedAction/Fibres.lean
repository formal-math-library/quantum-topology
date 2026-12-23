/-
The fibres of the families of group elements with a label in an extension.
-/
import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.ComplementaryLemmas.TwistedAction.Families
import Canon.Lemmas.InfinityCat.MonoidNerveTensor
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The fibres of the families with labels

The fibre of the families with labels over `[n]` is the product of the families of `n` elements with
the groupoid with one object that has the kernel of the extension as its automorphisms.  If the
extension is central, the functors between the fibres leave these automorphisms as they are.

## Main results

* `ComplementaryLemmas.TwistedAction.isIso_split`: the fibres.
* `ComplementaryLemmas.TwistedAction.isAssociatedFunctor_push`: the functors between them.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.MonoidNerve SSet
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.TwistedAction

variable {E Γ : Type} [Group E] [Group Γ] {π : E →* Γ}

/-- The automorphisms of a family: the labels in the kernel. -/
def loops (π : E →* Γ) (x : (barFunctor Γ).Elements) : SingleObj π.ker ⥤ Family π where
  obj _ := ⟨x⟩
  map k := ⟨𝟙 x, (show π.ker from k).1, (show π.ker from k).2.trans (tail_id x).symm⟩
  map_id _ := rfl
  map_comp _ _ := Family.Hom.ext (Category.comp_id _).symm rfl

theorem loops_forgetLabels (x : (barFunctor Γ).Elements) :
    loops π x ⋙ forgetLabels π = (Functor.const _).obj x :=
  rfl

/-- The automorphisms of a family, in the fibre. -/
def loopMap (π : E →* Γ) {X : (DeltaN.{0} 1)ᵒᵖ} (a : (barFunctor Γ).obj X) :
    nerve (SingleObj π.ker) ⟶ (fibre (nerveMap (toBase π)) (nerveEquiv.symm X) : SSet.{0}) :=
  Subcomplex.lift (nerveMap (loops π ((barFunctor Γ).elementsMk X a)))
    (range_le_fibre (nerveMap (toBase π)) (nerveEquiv.symm X) _
      (nerveMap_const (J := SingleObj π.ker) X))

/-- A family without labels and a label in the kernel. -/
def split (π : E →* Γ) (X : (DeltaN.{0} 1)ᵒᵖ) :
    (fibre (proj Γ) (nerveEquiv.symm X) : SSet.{0}) ⊗ nerve (SingleObj π.ker) ⟶
      (fibre (nerveMap (toBase π)) (nerveEquiv.symm X) : SSet.{0}) :=
  fibreElementsDesc (barFunctor Γ) X (loopMap π)

theorem split_app (X : (DeltaN.{0} 1)ᵒᵖ) (d : SimplexCategoryᵒᵖ) (a : (barFunctor Γ).obj X)
    (s : (nerve (SingleObj π.ker)).obj d) :
    ((split π X).app d ((fibreElementsEquiv (barFunctor Γ) X d).symm a, s)).1 =
      (show ComposableArrows (SingleObj π.ker) _ from s) ⋙
        loops π ((barFunctor Γ).elementsMk X a) :=
  congrArg Subtype.val (fibreElementsDesc_app (barFunctor Γ) X (loopMap π) d a s)

/-- A chain of families over one family has its labels in the kernel. -/
theorem exists_chain {n : ℕ} {x : (barFunctor Γ).Elements} (c : ComposableArrows (Family π) n)
    (hc : c ⋙ forgetLabels π = (Functor.const _).obj x) :
    ∃ s : ComposableArrows (SingleObj π.ker) n, s ⋙ loops π x = c := by
  have h {i j} (f : i ⟶ j) : (c.map f).label ∈ π.ker := by
    have h' := Functor.congr_hom hc f
    rw [MonoidHom.mem_ker, (c.map f).map_label]
    refine (congrArg tail h').trans ?_
    rw [tail_comp, tail_comp, tail_eqToHom, tail_eqToHom, mul_one, one_mul]
    exact tail_id x
  let s : ComposableArrows (SingleObj π.ker) n :=
    { obj := fun _ => SingleObj.star _
      map := fun f => (⟨_, h f⟩ : π.ker)
      map_id := fun i => Subtype.ext (congrArg Family.Hom.label (c.map_id i))
      map_comp := fun f g => Subtype.ext (congrArg Family.Hom.label (c.map_comp f g)) }
  exact ⟨s, functor_ext hc.symm rfl⟩

theorem loops_injective {n : ℕ} {x : (barFunctor Γ).Elements}
    {s t : ComposableArrows (SingleObj π.ker) n} (h : s ⋙ loops π x = t ⋙ loops π x) : s = t := by
  refine Functor.hext (fun _ => rfl) fun i j f => heq_of_eq (Subtype.ext ?_)
  have h' := (congr_arg_heq (fun r : ComposableArrows (Family π) n => (r.map f).label) h)
  exact eq_of_heq h'

instance isIso_split (X : (DeltaN.{0} 1)ᵒᵖ) : IsIso (split π X) := by
  have : ∀ d, IsIso ((split π X).app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨?_, fun c => ?_⟩
    · rintro ⟨x, s⟩ ⟨y, t⟩ h
      obtain ⟨a, rfl⟩ := (fibreElementsEquiv (barFunctor Γ) X d).symm.surjective x
      obtain ⟨b, rfl⟩ := (fibreElementsEquiv (barFunctor Γ) X d).symm.surjective y
      have h' := (split_app X d a s).symm.trans ((congrArg Subtype.val h).trans (split_app X d b t))
      obtain rfl : a = b :=
        eq_of_heq (Sigma.mk.inj (congrArg Family.base (Functor.congr_obj h' 0))).2
      exact Prod.ext rfl (loops_injective h')
    · obtain ⟨a, ha⟩ := (fibreElementsEquiv (barFunctor Γ) X d).symm.surjective
        ((fibreMap (p := nerveMap (toBase π)) (q := proj Γ) (nerveMap (forgetLabels π)) rfl
          (nerveEquiv.symm X)).app d c)
      obtain ⟨s, hs⟩ := exists_chain (x := (barFunctor Γ).elementsMk X a) c.1
        (congrArg Subtype.val ha).symm
      exact ⟨((fibreElementsEquiv (barFunctor Γ) X d).symm a, s),
        Subtype.ext ((split_app X d a s).trans hs)⟩
  exact NatIso.isIso_of_isIso_app _

/-! ### Transport -/

section Transport

variable (hπ : Function.Surjective π) (hK : π.ker ≤ Subgroup.center E) {X X' : (DeltaN.{0} 1)ᵒᵖ}
  (f : X ⟶ X')

/-- Transport of a family, with its automorphisms, along a map of the simplex category. -/
def transport (a : (barFunctor Γ).obj X) :
    loops π ((barFunctor Γ).elementsMk X a) ⟶
      loops π ((barFunctor Γ).elementsMk X' ((barFunctor Γ).map f a)) where
  app _ := ⟨⟨f, rfl⟩, (hπ (tail _)).choose, (hπ (tail _)).choose_spec⟩
  naturality _ _ k := Family.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    (Subgroup.mem_center_iff.1 (hK (show π.ker from k).2) _)

theorem transformationFunctor_transport (a : (barFunctor Γ).obj X) :
    transformationFunctor (transport hπ hK f a) ⋙ toBase π =
      CategoryTheory.Prod.fst (Fin 2) (SingleObj π.ker) ⋙ ComposableArrows.mk₁ f := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, p⟩
    fin_cases i <;> rfl
  · rintro ⟨i, p⟩ ⟨j, q⟩ ⟨g, k⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq (Category.comp_id _)
    · exact heq_of_eq (Category.comp_id _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g) (by decide)
    · exact heq_of_eq (Category.comp_id _)

/-- Transport of the fibres: the labels stay as they are. -/
def push : (fibre (nerveMap (toBase π)) (nerveEquiv.symm X) : SSet.{0}) ⟶
    (fibre (nerveMap (toBase π)) (nerveEquiv.symm X') : SSet.{0}) :=
  inv (split π X) ≫ (fibreElementsMap (barFunctor Γ) f ▷ _) ≫ split π X'

include hπ hK in
theorem isAssociatedFunctor_push :
    IsAssociatedFunctor (nerveMap (toBase π)) (nerve.edgeMk f) (push f) := by
  let H : (fibre (proj Γ) (nerveEquiv.symm X) : SSet.{0}) ⊗ nerve (SingleObj π.ker) ⊗ Δ[1] ⟶
      nerve (Family π) :=
    fibreElementsDesc (barFunctor Γ) X fun a => nerveHomotopy (transport hπ hK f a)
  have happ (d a s t) : H.app d ((fibreElementsEquiv (barFunctor Γ) X d).symm a, s, t) =
      (nerveHomotopy (transport hπ hK f a)).app d (s, t) :=
    fibreElementsDesc_app (Z := nerve (SingleObj π.ker) ⊗ Δ[1]) (barFunctor Γ) X _ d a (s, t)
  have hH : H ≫ nerveMap (toBase π) =
      snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) := by
    ext d ⟨x, s, t⟩
    obtain ⟨a, rfl⟩ := (fibreElementsEquiv (barFunctor Γ) X d).symm.surjective x
    refine (congrArg ((nerveMap (toBase π)).app d) (happ d a s t)).trans ?_
    exact congrArg (fun φ : nerve (SingleObj π.ker) ⊗ Δ[1] ⟶ nerve (DeltaN.{0} 1)ᵒᵖ =>
      φ.app d (s, t)) (nerveHomotopy_comp_nerveMap _ (toBase π) f
        (transformationFunctor_transport hπ hK f a))
  refine ⟨(inv (split π X) ▷ Δ[1]) ≫ (α_ _ _ _).hom ≫ H,
    ⟨?_, fun k => isCoCartesianEdge_toBase _⟩, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hH]
    simp
  · rw [ι₀_comp_assoc, IsIso.inv_comp_eq]
    ext d ⟨x, s⟩
    obtain ⟨a, rfl⟩ := (fibreElementsEquiv (barFunctor Γ) X d).symm.surjective x
    refine (happ d a s _).trans (Eq.trans ?_ (split_app X d a s).symm)
    exact congrArg (fun φ : nerve (SingleObj π.ker) ⟶ nerve (Family π) => φ.app d s)
      (ι₀_nerveHomotopy (transport hπ hK f a))
  · rw [ι₁_comp_assoc, push, Category.assoc, IsIso.inv_comp_eq, IsIso.hom_inv_id_assoc]
    ext d ⟨x, s⟩
    obtain ⟨a, rfl⟩ := (fibreElementsEquiv (barFunctor Γ) X d).symm.surjective x
    have h : ((split π X').app d ((fibreElementsMap (barFunctor Γ) f).app d
        ((fibreElementsEquiv (barFunctor Γ) X d).symm a), s)).1 =
          (nerveMap (loops π ((barFunctor Γ).elementsMk X' ((barFunctor Γ).map f a)))).app d s :=
      (congrArg (fun y => ((split π X').app d (y, s)).1)
        (fibreElementsMap_app_symm (barFunctor Γ) f d a)).trans (split_app X' d _ s)
    refine (happ d a s _).trans (Eq.trans ?_ h.symm)
    exact congrArg (fun φ : nerve (SingleObj π.ker) ⟶ nerve (Family π) => φ.app d s)
      (ι₁_nerveHomotopy (transport hπ hK f a))

end Transport

end ComplementaryLemmas.TwistedAction
