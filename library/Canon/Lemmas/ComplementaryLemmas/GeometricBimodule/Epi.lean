import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Modules

/-!
# Epimorphisms of graded modules over an arc ring

The quotient of a graded module by the image of a map is graded, so the epimorphisms are the
surjective maps.
-/

open CategoryTheory Khovanov

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {n : ℕ}

/-- A group that is spanned by subgroups with projections is their direct sum. -/
theorem isInternal_of_parts {X : Type*} [AddCommGroup X] {A : ℤ → Submodule ℤ X}
    (π : ℤ → X →ₗ[ℤ] X) (h : ∀ i j, ∀ x ∈ A i, π j x = if i = j then x else 0)
    (h' : ⨆ j, A j = ⊤) : DirectSum.IsInternal A := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun j => Submodule.disjoint_def.2 fun x hx hx' => ?_) h'
  have h1 : ⨆ (i) (_ : i ≠ j), A i ≤ LinearMap.ker (π j) := iSup₂_le fun i hi y hy =>
    (h i j y hy).trans (if_neg hi)
  exact ((h j j x hx).trans (if_pos rfl)).symm.trans (h1 hx')

variable {M N : ArcModule n} (f : M ⟶ N)

/-- The quotient of a graded module by the image of a map. -/
def quotientModule : ArcModule n where
  carrier := N.carrier ⧸ LinearMap.range f.1
  grading j := (N.grading j).map (LinearMap.range f.1).mkQ
  isInternal := isInternal_of_parts
    (fun j => (LinearMap.range f.1).mapQ _ (part (ofModule N) j) (by
      rintro _ ⟨v, rfl⟩
      exact ⟨part (ofModule M) j v, (map_part (ofModuleMap f) j v).symm⟩))
    (by
      rintro i j _ ⟨v, hv, rfl⟩
      exact (congrArg (LinearMap.range f.1).mkQ (part_apply (M := ofModule N) hv j)).trans
        ((apply_ite (LinearMap.range f.1).mkQ _ v 0).trans (by rw [map_zero])))
    ((Submodule.map_iSup _ _).symm.trans (by
      rw [N.isInternal.submodule_iSup_eq_top, Submodule.map_top, Submodule.range_mkQ]))
  act := (AddMonoidHom.mk' (fun x => (LinearMap.range f.1).mapQ _ (N.act x) (by
      rintro _ ⟨v, rfl⟩
      exact ⟨M.act x v, f.2.1 x v⟩))
    fun x y => Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg
      (LinearMap.range f.1).mkQ (LinearMap.congr_fun (map_add N.act x y) v))).toIntLinearMap
  act_mul x y := (Submodule.mkQ_surjective _).forall.2 fun v =>
    congrArg (LinearMap.range f.1).mkQ (N.act_mul x y v)
  act_one := (Submodule.mkQ_surjective _).forall.2 fun v =>
    congrArg (LinearMap.range f.1).mkQ (N.act_one v)
  act_mem := by
    rintro i j x _ hx ⟨v, hv, rfl⟩
    exact ⟨_, N.act_mem i j x v hx hv, rfl⟩
  finite := have := N.finite
    inferInstance

/-- The projection to the quotient. -/
def toQuotient : N ⟶ quotientModule f :=
  ⟨(LinearMap.range f.1).mkQ, fun _ _ => rfl, fun _ v hv => ⟨v, hv, rfl⟩⟩

/-- **Epimorphisms are surjective.** -/
theorem surjective_of_epi [Epi f] : Function.Surjective f.1 := fun w => by
  have h : toQuotient f = 0 := (cancel_epi f).1 (Subtype.ext (LinearMap.ext fun v =>
    (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩))
  exact (Submodule.Quotient.mk_eq_zero _).1
    (congrArg (fun g : N ⟶ quotientModule f => g.1 w) h)

/-- Surjective maps are epimorphisms. -/
theorem epi_of_surjective (hf : Function.Surjective f.1) : Epi f :=
  ⟨fun g h hgh => Subtype.ext (LinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ := hf w
    exact congrArg (fun k => k.1 v) hgh)⟩

end ComplementaryLemmas.GeometricBimodule
