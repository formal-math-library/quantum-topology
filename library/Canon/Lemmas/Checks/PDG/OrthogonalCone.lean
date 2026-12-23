/-
Modules that do not see quasi-isomorphisms: cones, sums and suspensions of them.
-/
import Canon.Lemmas.PDG.InductionAdjunction
import Canon.Lemmas.PDG.Derived.SuspensionSquare
import Canon.Lemmas.PDG.Derived.Sums

/-!
# Cones and sums of orthogonal p-DG modules

A p-DG module is left orthogonal to the quasi-isomorphisms if morphisms out of it in the homotopy
category do not change along a quasi-isomorphism. Such modules are closed under

* direct sums (`Checks.PDGResolution.leftOrthogonal_sum`),
* the suspension (`Checks.PDGResolution.leftOrthogonal_suspension`),
* cones (`Checks.PDGResolution.leftOrthogonal_cone`).
-/

noncomputable section

open CategoryTheory

namespace Checks.PDGResolution

open PDG

section Exact

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {W : MorphismProperty C}
  {X Y Z S T : C} {u : X ⟶ Y} {i : Y ⟶ Z} {j : Z ⟶ S} {l : S ⟶ T}

/-- In a sequence of five objects, each morphism a weak cokernel of the one before, the middle
object is left orthogonal when the other four are. -/
theorem leftOrthogonal_of_weakCokernels (hui : u ≫ i = 0) (hjl : j ≫ l = 0)
    (hi : ∀ ⦃M : C⦄ (f : Y ⟶ M), u ≫ f = 0 → ∃ g, i ≫ g = f)
    (hj : ∀ ⦃M : C⦄ (f : Z ⟶ M), i ≫ f = 0 → ∃ g, j ≫ g = f)
    (hl : ∀ ⦃M : C⦄ (f : S ⟶ M), j ≫ f = 0 → ∃ g, l ≫ g = f)
    (hX : W.LeftOrthogonal X) (hY : W.LeftOrthogonal Y) (hS : W.LeftOrthogonal S)
    (hT : W.LeftOrthogonal T) : W.LeftOrthogonal Z := fun M N f hf => by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · rw [← sub_eq_zero]
    have hc : (a - b) ≫ f = 0 := by rw [Preadditive.sub_comp, sub_eq_zero]; exact hab
    generalize a - b = c at hc ⊢
    have h₁ : i ≫ c = 0 := (hY f hf).1 (by simp [hc])
    obtain ⟨c, rfl⟩ := hj c h₁
    obtain ⟨e, he⟩ := hl (c ≫ f) (by rw [← Category.assoc, hc])
    obtain ⟨e, rfl⟩ := (hT f hf).2 e
    have h₂ : c = l ≫ e := (hS f hf).1 (by simpa using he.symm)
    rw [h₂, ← Category.assoc, hjl, Limits.zero_comp]
  · obtain ⟨c, hc⟩ := (hY f hf).2 (i ≫ b)
    dsimp only at hc
    have h₁ : u ≫ c = 0 := (hX f hf).1 <| by
      simp only [Category.assoc, hc, Limits.zero_comp]
      rw [← Category.assoc, hui, Limits.zero_comp]
    obtain ⟨c, rfl⟩ := hi c h₁
    obtain ⟨d, hd⟩ := hj (b - c ≫ f) (by rw [Preadditive.comp_sub, ← hc, Category.assoc, sub_self])
    obtain ⟨d, rfl⟩ := (hS f hf).2 d
    exact ⟨c + j ≫ d, by simp [hd]⟩

end Exact

section Modules

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

/-- The suspension is an equivalence of the homotopy category. -/
theorem isEquivalence_homotopySuspension (A : Alg k p δ) :
    (HomotopyCategory.suspension A).IsEquivalence := by
  let S := HomotopyCategory.suspension A
  let t : ℤ := -((p : ℤ) * δ)
  have : (homotopyShift A t).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (homotopyShift A t) (homotopyShift A (-t))
      ((homotopyShiftZeroIso A).symm ≪≫ (homotopyShiftCompIso A t (-t) 0 (neg_add_cancel t)).symm)
      (homotopyShiftCompIso A (-t) t 0 (add_neg_cancel t) ≪≫
        homotopyShiftZeroIso A)).isEquivalence_functor
  have hSS : (S ⋙ S).IsEquivalence :=
    Functor.isEquivalence_of_iso (homotopySuspensionSquareIso A).symm
  have hf : S.Faithful := Functor.Faithful.of_comp S S
  exact
    { faithful := hf
      essSurj := ⟨fun X =>
        ⟨S.obj ((S ⋙ S).objPreimage X), ⟨(S ⋙ S).objObjPreimageIso X⟩⟩⟩
      full := ⟨fun {X Y} g => by
        obtain ⟨h, hh⟩ := (S ⋙ S).map_surjective (S.map g)
        exact ⟨h, S.map_injective hh⟩⟩ }

/-- The suspension of an orthogonal module is orthogonal. -/
theorem leftOrthogonal_suspension {X : HomotopyCategory A} (hX : (quasiIso A).LeftOrthogonal X) :
    (quasiIso A).LeftOrthogonal ((HomotopyCategory.suspension A).obj X) := by
  let S := HomotopyCategory.suspension A
  let T := homotopyShift A ((p : ℤ) * δ) ⋙ S
  have := isEquivalence_homotopySuspension A
  let e : T ⋙ S ≅ 𝟭 _ := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (homotopySuspensionSquareIso A) ≪≫
    homotopyShiftCompIso A _ _ 0 (neg_add_cancel _) ≪≫ homotopyShiftZeroIso A
  let e' : S.asEquivalence.inverse ≅ T :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight e.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft T S.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _
  refine (S.asEquivalence.toAdjunction.ofNatIsoRight e').leftOrthogonal_obj (fun M N f hf => ?_) hX
  obtain ⟨f, hf, rfl⟩ := hf
  exact ⟨_, Mod.isQuasiIso_suspensionMap (isQuasiIso_shift _ hf), rfl⟩

/-- A morphism of the homotopy category that kills `u` extends to the cone of `u`. -/
theorem exists_map_coneIncl_comp {X Y : Mod A} (u : X ⟶ Y) ⦃M : HomotopyCategory A⦄
    (f : (toHomotopy A).obj Y ⟶ M) (h : (toHomotopy A).map u ≫ f = 0) :
    ∃ g, (toHomotopy A).map (Mod.coneIncl u) ≫ g = f := by
  obtain ⟨f, rfl⟩ := (toHomotopy A).map_surjective (Y := M.as) f
  have h' : (toHomotopy A).map (u ≫ f) = (toHomotopy A).map 0 := by
    rw [Functor.map_comp, Functor.map_zero]
    exact h
  obtain ⟨g, hg⟩ := Mod.exists_coneIncl_comp_eq u f
    (((functor_map_eq_iff _ _).1 h').congr fun m => by simp)
  exact ⟨(toHomotopy A).map g, ((toHomotopy A).map_comp _ _).symm.trans (congrArg _ hg)⟩

/-- A morphism followed by the inclusion into its cone is zero in the homotopy category. -/
theorem map_comp_map_coneIncl {X Y : Mod A} (u : X ⟶ Y) :
    (toHomotopy A).map u ≫ (toHomotopy A).map (Mod.coneIncl u) = 0 := by
  rw [← Functor.map_comp, ← Functor.map_zero (toHomotopy A), functor_map_eq_iff]
  exact (Mod.isNullHomotopic_comp_coneIncl u).congr fun m => by simp

/-- Orthogonality does not distinguish isomorphic objects. -/
theorem leftOrthogonal_of_iso {C : Type*} [Category C] {W : MorphismProperty C} {X Y : C}
    (e : X ≅ Y) (hX : W.LeftOrthogonal X) : W.LeftOrthogonal Y := fun M N f hf => by
  refine ⟨fun a b h => (cancel_epi e.hom).1 ((hX f hf).1 ?_), fun b => ?_⟩
  · simpa using congrArg (e.hom ≫ ·) h
  · obtain ⟨a, ha⟩ := (hX f hf).2 (e.hom ≫ b)
    exact ⟨e.inv ≫ a, by simpa using congrArg (e.inv ≫ ·) ha⟩

/-- The cone of the inclusion into a cone is orthogonal when the source is. -/
theorem leftOrthogonal_cone_coneIncl {X Y : Mod A} (u : X ⟶ Y)
    (hX : (quasiIso A).LeftOrthogonal ((toHomotopy A).obj X)) :
    (quasiIso A).LeftOrthogonal ((toHomotopy A).obj (Mod.cone (Mod.coneIncl u))) := by
  obtain ⟨φ, -, hφ⟩ := Mod.exists_isIso_of_split (ι := Mod.coneIncl u) (v := Mod.coneProj u)
    (r := LinearMap.fst A.carrier Y.carrier (Fin (p - 1) → X.carrier))
    (σ := (LinearMap.inr A.carrier Y.carrier (Fin (p - 1) → X.carrier)).comp
      (LinearMap.snd A.carrier (Mod.zero A).carrier (Fin (p - 1) → X.carrier)))
    (fun i x hx => (Submodule.mem_prod.1 hx).1)
    (fun i x hx => Submodule.mem_prod.2 ⟨zero_mem _, (Submodule.mem_prod.1 hx).2⟩)
    (fun _ => rfl) (fun _ => Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl)
    (fun x => Prod.ext (add_zero x.1) (zero_add x.2))
  exact leftOrthogonal_of_iso (asIso ((toHomotopy A).map φ)).symm (leftOrthogonal_suspension hX)

/-- The cone of a morphism of orthogonal modules is orthogonal. -/
theorem leftOrthogonal_cone {X Y : Mod A} (u : X ⟶ Y)
    (hX : (quasiIso A).LeftOrthogonal ((toHomotopy A).obj X))
    (hY : (quasiIso A).LeftOrthogonal ((toHomotopy A).obj Y)) :
    (quasiIso A).LeftOrthogonal ((toHomotopy A).obj (Mod.cone u)) :=
  leftOrthogonal_of_weakCokernels (map_comp_map_coneIncl u) (map_comp_map_coneIncl _)
    (exists_map_coneIncl_comp u) (exists_map_coneIncl_comp _) (exists_map_coneIncl_comp _) hX hY
    (leftOrthogonal_cone_coneIncl u hX) (leftOrthogonal_cone_coneIncl _ hY)

omit [Fact p.Prime] [CharP k p] in
/-- A direct sum of orthogonal modules is orthogonal. -/
theorem leftOrthogonal_sum {ι : Type u} (Y : ι → Mod A)
    (hY : ∀ i, (quasiIso A).LeftOrthogonal ((toHomotopy A).obj (Y i))) :
    (quasiIso A).LeftOrthogonal ((toHomotopy A).obj (Mod.sum Y)) := fun M N f hf => by
  refine ⟨fun a b h => Limits.Cofan.IsColimit.hom_ext (isColimitSumCofan Y) _ _ fun i =>
    (hY i f hf).1 ?_, fun b => ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg ((sumCofan Y).inj i ≫ ·) h).trans (Category.assoc _ _ _).symm)
  · choose a ha using fun i => (hY i f hf).2 ((sumCofan Y).inj i ≫ b)
    refine ⟨Limits.Cofan.IsColimit.desc (isColimitSumCofan Y) a,
      Limits.Cofan.IsColimit.hom_ext (isColimitSumCofan Y) _ _ fun i => ?_⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) (Limits.Cofan.IsColimit.fac _ _ i)).trans (ha i))

end Modules

end Checks.PDGResolution
