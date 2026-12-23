/-
The resolution by free modules splits monomorphisms.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.CoverComplex

/-!
# The resolution by free modules splits monomorphisms

Over a field a monomorphism of modules is split on values, so the resolution by powers of the free
cover sends it to a map of complexes that is a split monomorphism in every degree.  Hence every
additive functor applied after the resolution, totalised or not, keeps monomorphisms.

## Main results

* `HomologicalComplex₂.isSplitMono_total_map_f`
* `CategoryTheory.Linear.RightModule.isSplitMono_familySum_map`
* `CategoryTheory.Linear.RightModule.preservesMonomorphisms_coverComplex_totalisation`
-/

universe v

open CategoryTheory Limits ComplexShape TensorProduct

noncomputable section

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C] {K L : HomologicalComplex₂ C (up ℤ) (up ℤ)}
  [K.HasTotal (up ℤ)] [L.HasTotal (up ℤ)]

/-- Split monomorphisms of the terms give split monomorphisms of the terms of the total complex. -/
theorem isSplitMono_total_map_f (φ : K ⟶ L) (h : ∀ p q, IsSplitMono ((φ.f p).f q)) (n : ℤ) :
    IsSplitMono ((total.map φ (up ℤ)).f n) := by
  let r (p q : ℤ) := (h p q).exists_splitMono.some
  let s : L.toGradedObject ⟶ K.toGradedObject := fun pq => (r pq.1 pq.2).retraction
  have e : toGradedObjectMap φ ≫ s = 𝟙 _ := funext fun pq => (r pq.1 pq.2).id
  refine ⟨⟨⟨GradedObject.mapMap s _ n, ?_⟩⟩⟩
  have h₁ := GradedObject.mapMap_comp (toGradedObjectMap φ) s (π (up ℤ) (up ℤ) (up ℤ))
  rw [e, GradedObject.mapMap_id] at h₁
  exact (congrFun h₁ n).symm

end HomologicalComplex₂

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

/-- **Over a field sums of tensor products with given modules split monomorphisms.** -/
theorem isSplitMono_familySum_map (K : C → RightModule k D) {M N : RightModule k C} (f : M ⟶ N)
    [Mono f] : IsSplitMono ((familySum K).map f) := by
  classical
  have hf (A : C) : ∃ r : N.obj.obj A →ₗ[k] M.obj.obj A, r ∘ₗ (f.hom.app A).hom = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2
      ((ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono ((valueAt k A).map f)))))
  choose r hr using hf
  let s : (familySum K).obj N ⟶ (familySum K).obj M := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (DirectSum.lmap fun A => (r A).rTensor ((K A).obj.obj B))
      naturality := fun B B' g => ModuleCat.hom_ext <| by
        refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
        show DirectSum.lmap (fun A => (r A).rTensor ((K A).obj.obj B'))
            (DirectSum.lmap (fun A => ((K A).obj.map g).hom.lTensor (N.obj.obj A))
              (DirectSum.lof k C _ A (x ⊗ₜ y))) =
          DirectSum.lmap (fun A => ((K A).obj.map g).hom.lTensor (M.obj.obj A))
            (DirectSum.lmap (fun A => (r A).rTensor ((K A).obj.obj B))
              (DirectSum.lof k C _ A (x ⊗ₜ y)))
        rw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof]
        rfl }
  refine ⟨⟨⟨s, familySum_hom_ext fun A B x y => ?_⟩⟩⟩
  refine (congrArg (s.hom.app B) (familySum_map_app_incl K f A B x y)).trans ?_
  refine (DirectSum.lmap_lof (R := k) (fun A => (r A).rTensor ((K A).obj.obj B)) A _).trans ?_
  exact congrArg (fun z => incl K M A B (z ⊗ₜ y)) (LinearMap.congr_fun (hr A) x)

/-- The resolution of a monomorphism is a split monomorphism in every degree. -/
theorem isSplitMono_coverComplex_map_f {M N : RightModule k C} (f : M ⟶ N) [Mono f] (p : ℤ) :
    IsSplitMono (((coverComplex k C).map f).f p) :=
  match p with
  | Int.negSucc n =>
    have := mono_powerMap f (n + 1)
    isSplitMono_familySum_map (corep k) (powerMap f (n + 1))
  | Int.ofNat 0 => isSplitMono_familySum_map (corep k) f
  | Int.ofNat (_ + 1) => ⟨⟨⟨0, (isZero_zero _).eq_of_src _ _⟩⟩⟩

variable {A B : Type*} [Category* A] [Preadditive A] [Category* B] [Preadditive B]
  [HasZeroObject B] [∀ W : HomologicalComplex₂ A (up ℤ) (up ℤ), W.HasTotal (up ℤ)]

/-- **Additive functors after the totalised resolution keep monomorphisms.** -/
theorem preservesMonomorphisms_coverComplex_totalisation
    (Γ : RightModule k C ⥤ CochainComplex A ℤ) [Γ.PreservesZeroMorphisms] (T : A ⥤ B)
    [T.PreservesZeroMorphisms] :
    ((coverComplex k C ⋙ HomologicalComplex₂.totalisation Γ) ⋙
      T.mapHomologicalComplex (up ℤ)).PreservesMonomorphisms where
  preserves {M N} f _ := by
    refine @HomologicalComplex.mono_of_mono_f _ _ _ _ _ _ _ _ fun n => ?_
    let φ := (Γ.mapHomologicalComplex (up ℤ)).map ((coverComplex k C).map f)
    have : IsSplitMono ((HomologicalComplex₂.total.map φ (up ℤ)).f n) :=
      HomologicalComplex₂.isSplitMono_total_map_f φ (fun p q =>
        have := isSplitMono_coverComplex_map_f f p
        inferInstanceAs (IsSplitMono ((Γ ⋙ HomologicalComplex.eval A (up ℤ) q).map
          (((coverComplex k C).map f).f p)))) n
    exact inferInstanceAs (Mono (T.map ((HomologicalComplex₂.total.map φ (up ℤ)).f n)))

end CategoryTheory.Linear.RightModule

end
