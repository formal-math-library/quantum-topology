/-
The suspension of the derived category as the cokernel of an embedding into acyclic modules.
-/
import Canon.Lemmas.Checks.PDG.Suspension
import Canon.Lemmas.FurtherTheory.PDGTriangle.Maps
import Canon.Lemmas.PDG.Derived.ConeRetract
import Canon.Lemmas.PDG.Derived.ShortExact

/-!
# The suspension as a cokernel

Two descriptions of the suspension among the functors on the derived category of a p-DG algebra
over a field, up to isomorphism. It extends the cokernel of any natural embedding of the p-DG
modules into acyclic ones, and it extends the tensor product with the p-complex `Ṽ{-p}`, which is
the source's definition.
-/

open CategoryTheory PDG FurtherTheory.PDGTriangle

namespace Checks.SuspensionCokernel

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

/-- A surjective morphism whose kernel is contractible over the ground field becomes invertible in
the derived category. -/
theorem isIso_of_exact {X Y W : Mod A} {ι : X ⟶ Y} {v : Y ⟶ W}
    (hι : Function.Injective ι.toLinearMap) (hv : Function.Surjective v.toLinearMap)
    (hex : ∀ y, v.toLinearMap y = 0 ↔ ∃ x, ι.toLinearMap x = y)
    (hX : IsNullHomotopic k (M := X) (N := X) fun x => x) : IsIso (toDerivedMap v) := by
  obtain ⟨r, σ, hr, hσ, hrι, hvσ, hsum⟩ := Mod.exists_graded_splitting hι hv hex
  exact isIso_toDerivedMap (isQuasiIso_splitEpi hr hσ hrι hvσ hsum hX)

variable [Fact p.Prime] [CharP k p] {P S : Mod A ⥤ Mod A} {ι : 𝟭 (Mod A) ⟶ P} {v : P ⟶ S}

/-- The cokernel of an embedding into acyclic modules is isomorphic to the suspension, naturally. -/
theorem nonempty_iso (hP : ∀ M, IsQuasiIso (0 : P.obj M ⟶ Mod.zero A))
    (hι : ∀ M, Function.Injective (ι.app M).toLinearMap)
    (hv : ∀ M, Function.Surjective (v.app M).toLinearMap)
    (hex : ∀ M y, (v.app M).toLinearMap y = 0 ↔ ∃ x, (ι.app M).toLinearMap x = y) :
    Nonempty (S ⋙ toHomotopy A ⋙ derivedQ A ≅
      toHomotopy A ⋙ derivedQ A ⋙ DerivedCategory.suspension A) := by
  have h0 : ∀ M x, (v.app M).toLinearMap ((ι.app M).toLinearMap x) = 0 := fun M x =>
    (hex M _).2 ⟨x, rfl⟩
  let q : ∀ M, Mod.cone (ι.app M) ⟶ S.obj M := fun M =>
    { toLinearMap := (v.app M).toLinearMap.comp (LinearMap.fst A.carrier (P.obj M).carrier
        (Fin (p - 1) → M.carrier))
      map_mem := fun i x hx => (v.app M).map_mem i _ (Submodule.mem_prod.1 hx).1
      map_d := fun x => by
        change (v.app M).toLinearMap ((Mod.cone (ι.app M)).d x).1 = _
        rw [Mod.cone_d_fst, map_add, (v.app M).map_d, map_sum]
        refine (congrArg _ (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero _)
        split_ifs
        · exact h0 M _
        · exact map_zero _ }
  have hq : ∀ M, IsIso (toDerivedMap (q M)) := fun M =>
    isIso_of_exact (ι := Mod.coneMap (u := 𝟙 M) (u' := ι.app M) (𝟙 M) (ι.app M) rfl)
      (fun x y h => Prod.ext (hι M (congrArg Prod.fst h))
        (congrArg (fun z : (Mod.cone (ι.app M)).carrier => z.2) h))
      (fun y => (hv M y).imp' (fun x => (x, 0)) fun x hx => hx)
      (fun y => (hex M y.1).trans ⟨fun ⟨x, hx⟩ => ⟨(x, y.2), Prod.ext hx rfl⟩,
        fun ⟨x, hx⟩ => ⟨x.1, congrArg Prod.fst hx⟩⟩) (Mod.isNullHomotopic_cone_id M).base
  have hp : ∀ M, IsIso (toDerivedMap (Mod.coneProj (ι.app M))) := fun M => by
    obtain ⟨g, -, -, hg, -⟩ := hP M
    refine isIso_of_exact (ι := Mod.coneIncl (ι.app M)) (fun x y h => congrArg Prod.fst h)
      (fun y => ⟨(0, y.2), Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl⟩)
      (fun y => ⟨fun h => ⟨y.1, Prod.ext rfl (congrArg Prod.snd h).symm⟩, fun ⟨x, hx⟩ => ?_⟩)
      (hg.neg.congr fun x => ?_)
    · exact Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) (congrArg Prod.snd hx).symm
    · change -(g 0 - x) = x
      rw [map_zero, zero_sub, neg_neg]
  let e : ∀ M, toDerived (S.obj M) ≅ toDerived (Mod.suspension M) := fun M =>
    (@asIso _ _ _ _ _ (hq M)).symm ≪≫ @asIso _ _ _ _ _ (hp M)
  refine ⟨NatIso.ofComponents e fun {M N} f => ?_⟩
  let c := Mod.coneMap (u := ι.app M) (u' := ι.app N) f (P.map f) (ι.naturality f)
  have h₁ : toDerivedMap (q M) ≫ toDerivedMap (S.map f) = toDerivedMap c ≫ toDerivedMap (q N) := by
    rw [← toDerivedMap_comp, ← toDerivedMap_comp]
    exact congrArg toDerivedMap (Mod.hom_ext fun x =>
      congrArg (fun g => g.toLinearMap x.1) (v.naturality f).symm)
  have h₂ : toDerivedMap c ≫ toDerivedMap (Mod.coneProj (ι.app N)) =
      toDerivedMap (Mod.coneProj (ι.app M)) ≫ toDerivedMap (Mod.suspensionMap f) := by
    rw [← toDerivedMap_comp, ← toDerivedMap_comp]
    exact congrArg toDerivedMap (Mod.hom_ext fun x =>
      Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl)
  change toDerivedMap (S.map f) ≫ (e N).hom = (e M).hom ≫ toDerivedMap (Mod.suspensionMap f)
  rw [← cancel_epi (toDerivedMap (q M)), reassoc_of% h₁]
  simp [e, h₂]

omit [Fact p.Prime] [CharP k p] in
/-- A functor on the derived category is isomorphic to another one when they are so on the images of
p-DG modules, naturally. -/
theorem nonempty_iso_of_comp {F G : DerivedCategory A ⥤ DerivedCategory A}
    (e : toHomotopy A ⋙ derivedQ A ⋙ F ≅ toHomotopy A ⋙ derivedQ A ⋙ G) : Nonempty (F ≅ G) :=
  have (H : DerivedCategory A ⥤ DerivedCategory A) :
    Localization.Lifting (derivedQ A) (quasiIso A) (derivedQ A ⋙ H) H := ⟨Iso.refl _⟩
  ⟨Localization.liftNatIso (derivedQ A) (quasiIso A) _ _ _ _
    (CategoryTheory.Quotient.natIsoLift _ e)⟩

/-- **The suspension is the cokernel of an embedding into acyclic modules.** Let `M → P M → S M` be
short exact sequences of p-DG modules, natural in `M`, with `P M` acyclic. A functor on the derived
category is isomorphic to the suspension exactly when it sends the image of `M` to that of `S M`,
naturally in `M`. -/
theorem nonempty_iso_iff (hP : ∀ M, IsQuasiIso (0 : P.obj M ⟶ Mod.zero A))
    (hι : ∀ M, Function.Injective (ι.app M).toLinearMap)
    (hv : ∀ M, Function.Surjective (v.app M).toLinearMap)
    (hex : ∀ M y, (v.app M).toLinearMap y = 0 ↔ ∃ x, (ι.app M).toLinearMap x = y)
    (F : DerivedCategory A ⥤ DerivedCategory A) :
    Nonempty (F ≅ DerivedCategory.suspension A) ↔
      Nonempty (toHomotopy A ⋙ derivedQ A ⋙ F ≅ S ⋙ toHomotopy A ⋙ derivedQ A) := by
  obtain ⟨e⟩ := nonempty_iso hP hι hv hex
  exact ⟨fun ⟨a⟩ => ⟨Functor.isoWhiskerLeft (toHomotopy A ⋙ derivedQ A) a ≪≫ e.symm⟩, fun ⟨a⟩ =>
    nonempty_iso_of_comp (a ≪≫ e)⟩

/-- **The suspension is the tensor product with `Ṽ{-p}`**, where `Ṽ` is the balanced p-complex of
dimension `p - 1`: a functor on the derived category is isomorphic to the suspension exactly when it
sends the image of `M` to that of the tensor product, naturally in `M`. -/
theorem nonempty_iso_iff_tensor {A : Alg k p 2} {V : Mod (Ground.alg k p 2)}
    {v : Module.Basis (Fin (p - 1)) k V.carrier} (hv : PDGSuspension.IsBalanced v)
    (F : DerivedCategory A ⥤ DerivedCategory A) :
    Nonempty (F ≅ DerivedCategory.suspension A) ↔
      ∃ e : ∀ M, F.obj (toDerived M) ≅ toDerived (M.tensorMod (V.shift (-p))),
        ∀ {M N : Mod A} (f : M ⟶ N), F.map (toDerivedMap f) ≫ (e N).hom =
          (e M).hom ≫ toDerivedMap (Mod.rTensorHom f (V.shift (-p))) := by
  obtain ⟨t, -, ht⟩ := PDGSuspension.exists_iso (A := A) hv
  let b (M : Mod A) : (DerivedCategory.suspension A).obj (toDerived M) ≅
    toDerived (M.tensorMod (V.shift (-p))) := (toHomotopy A ⋙ derivedQ A).mapIso (t M)
  have hb {M N : Mod A} (f : M ⟶ N) :
      (DerivedCategory.suspension A).map (toDerivedMap f) ≫ (b N).hom =
        (b M).hom ≫ toDerivedMap (Mod.rTensorHom f (V.shift (-p))) :=
    (toDerivedMap_comp _ _).symm.trans
      ((congrArg toDerivedMap (ht f)).trans (toDerivedMap_comp _ _))
  refine ⟨fun ⟨a⟩ => ⟨fun M => a.app (toDerived M) ≪≫ b M, fun {M N} f => ?_⟩, fun ⟨e, he⟩ =>
    nonempty_iso_of_comp (NatIso.ofComponents (fun M => e M ≪≫ (b M).symm) fun {M N} f => ?_)⟩
  · rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← hb, Iso.app_hom, a.hom.naturality_assoc,
      Iso.app_hom]
  · change F.map (toDerivedMap f) ≫ (e N).hom ≫ (b N).inv =
      ((e M).hom ≫ (b M).inv) ≫ (DerivedCategory.suspension A).map (toDerivedMap f)
    rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc, hb, Iso.inv_hom_id_assoc,
      he]

end Checks.SuspensionCokernel
