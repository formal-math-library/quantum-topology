/-
The levels of the spectrum of a Γ-space as coends.
-/
import Canon.CobordismProgram.DeloopingSpectrum

/-!
# The levels of the spectrum of a Γ-space as coends

A Γ-space `A` has at a pointed simplicial set `K` the value `∫^m K^m × A⟨m⟩`, the set of the
`(f; x)`, where `f` is a pointed map from `⟨m⟩` to `K`, with `(α ≫ f; x)` and `(f; A(α)(x))`
identified.  The levels of the spectrum of `A` are its values at the spheres.

## Main results

* `CobordismProgram.exists_deloopingSpectrum_coend`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismProgram

/-- **The spectrum of a Γ-space by coends.**  It is the realisation of a spectrum `E` of simplicial
sets whose `n`-th level is the value of the Γ-space at the `n`-sphere: its simplices are the classes
`q m f x` of a pointed map `f` from `⟨m⟩` to the `n`-sphere and a simplex `x` of `A⟨m⟩`, where
`(α ≫ f, x)` and `(f, A(α)(x))` have the same class for every pointed map `α`, and nothing else is
identified.  The structure map at a simplex `e` of the interval is the inclusion of the slice at `e`
of the next sphere. -/
theorem exists_deloopingSpectrum_coend (A : SegalGamma ⥤ SSet.{u})
    (h : ∀ k, Unique ((A.obj (0 : ℕ)).obj k)) :
    ∃ (E : SSet.Spectrum.{u}) (q : ∀ {n k} (m : SegalGamma),
        (m ⟶ (sphereIndex n).obj k) → (A.obj m).obj k → (E.X n).obj k),
      deloopingSpectrum.obj A = spectrumRealisation.obj E ∧
      (∀ {n k l} (θ : k ⟶ l) m f x,
        (E.X n).map θ (q m f x) = q m (f ≫ (sphereIndex n).map θ) ((A.obj m).map θ x)) ∧
      (∀ {n k} m f x (e : (Δ[1] : SSet.{u}).obj k),
        (E.σ n).app k (q m f x, e) = q m (f ≫ sliceMap n e) x) ∧
      (∀ {n k} (y : (E.X n).obj k), ∃ m f x, q m f x = y) ∧
      ∀ {n k} (a b : (m : SegalGamma) × (m ⟶ (sphereIndex n).obj k) × (A.obj m).obj k),
        q a.1 a.2.1 a.2.2 = q b.1 b.2.1 b.2.2 ↔
          Relation.EqvGen (fun a b => ∃ α : a.1 ⟶ b.1,
            a.2.1 = α ≫ b.2.1 ∧ b.2.2 = (A.map α).app k a.2.2) a b := by
  refine ⟨deloopingSpectrumSSet A, fun {n k} m f x => Quot.mk _ (some ((A.map f).app k x)), rfl,
    fun {n k l} θ m f x => ?_, fun {n k} m f x e => ?_, fun {n k} y => ?_,
    fun {n k} a b => ⟨fun H => ?_, fun H => ?_⟩⟩
  · refine congrArg (fun y => Quot.mk _ (some y)) ?_
    rw [A.map_comp]
    exact (NatTrans.naturality_apply (A.map f ≫ A.map ((sphereIndex n).map θ)) θ x).symm
  · refine congrArg (fun y => Quot.mk _ (some y)) ?_
    rw [A.map_comp]
    exact ConcreteCategory.congr_hom ((A.obj ((sphereIndex (n + 1)).obj k)).map_id k) _
  · obtain ⟨_ | a⟩ := y
    · exact ⟨(0 : ℕ), fromZero _, (h k).default, Quot.sound ⟨rfl, (h k).default, rfl⟩⟩
    · exact ⟨_, 𝟙 _, a, congrArg (fun y => Quot.mk _ (some y))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) k) a)⟩
  · have H' : (A.map a.2.1).app k a.2.2 = (A.map b.2.1).app k b.2.2 :=
      congrArg (Quot.lift (fun y => y.elim ((A.map (fromZero _)).app k (h k).default) id) (by
        rintro _ _ ⟨rfl, x, rfl⟩
        exact congrArg ((A.map (fromZero _)).app k) ((h k).uniq x))) H
    have key (c : (m : SegalGamma) × (m ⟶ (sphereIndex n).obj k) × (A.obj m).obj k) :=
      Relation.EqvGen.rel (r := fun a b : (m : SegalGamma) × (m ⟶ (sphereIndex n).obj k) ×
          (A.obj m).obj k => ∃ α : a.1 ⟶ b.1, a.2.1 = α ≫ b.2.1 ∧ b.2.2 = (A.map α).app k a.2.2)
        c ⟨_, 𝟙 _, (A.map c.2.1).app k c.2.2⟩ ⟨c.2.1, (Category.comp_id _).symm, rfl⟩
    exact (key a).trans _ _ _ (H' ▸ (key b).symm _ _)
  · induction H with
    | rel a b hab =>
      obtain ⟨m, f, x⟩ := a
      obtain ⟨m', f', x'⟩ := b
      obtain ⟨(α : m ⟶ m'), (rfl : f = α ≫ f'), (rfl : x' = (A.map α).app k x)⟩ := hab
      exact congrArg (fun y => Quot.mk _ (some y))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp α f') k) x)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end CobordismProgram
