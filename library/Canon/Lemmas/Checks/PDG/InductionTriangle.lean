/-
Induction of p-DG modules preserves exact triangles.
-/
import Canon.Lemmas.Checks.PDG.InductionAdjoint
import Canon.Lemmas.Checks.PDG.InductionCone
import Canon.Lemmas.FurtherTheory.PDGTriangle.Maps
import Canon.Lemmas.PDG.Derived.ConeCompact

/-!
# Induction and exact triangles

Quasi-isomorphic morphisms of p-DG modules have quasi-isomorphic cones
(`Checks.PDGResolution.nonempty_cone_iso`), the induction along a morphism of p-DG algebras over a
field is computed on resolutions (`Checks.PDGResolution.nonempty_iso_induce`), and it takes exact
triangles to exact triangles (`Checks.PDGResolution.exists_isExactTriple_of_isInduction`).
-/

noncomputable section

open CategoryTheory FurtherTheory.PDGTriangle

namespace Checks.PDGResolution

open PDG

section FiveLemma

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y Z S T X' Y' Z' S' T' : C}
  {u : X ⟶ Y} {i : Y ⟶ Z} {j : Z ⟶ S} {l : S ⟶ T}
  {u' : X' ⟶ Y'} {i' : Y' ⟶ Z'} {j' : Z' ⟶ S'} {l' : S' ⟶ T'}
  {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} {s : S ⟶ S'} {t : T ⟶ T'}

/-- The five lemma for two sequences in which each morphism is a weak cokernel of the one before. -/
theorem isIso_of_weakCokernels [IsIso a] [IsIso b] [IsIso s] [IsIso t]
    (h₁ : u ≫ b = a ≫ u') (h₂ : i ≫ c = b ≫ i') (h₃ : j ≫ s = c ≫ j') (h₄ : l ≫ t = s ≫ l')
    (hui : u ≫ i = 0) (hjl : j' ≫ l' = 0)
    (hi' : ∀ ⦃M : C⦄ (f : Y' ⟶ M), u' ≫ f = 0 → ∃ g, i' ≫ g = f)
    (hj : ∀ ⦃M : C⦄ (f : Z ⟶ M), i ≫ f = 0 → ∃ g, j ≫ g = f)
    (hj' : ∀ ⦃M : C⦄ (f : Z' ⟶ M), i' ≫ f = 0 → ∃ g, j' ≫ g = f)
    (hl : ∀ ⦃M : C⦄ (f : S ⟶ M), j ≫ f = 0 → ∃ g, l ≫ g = f) : IsIso c := by
  have hinj : ∀ ⦃M : C⦄ (g : Z' ⟶ M), c ≫ g = 0 → g = 0 := fun M g hg => by
    have h : i' ≫ g = 0 := by
      rw [← cancel_epi b, ← Category.assoc, ← h₂, Category.assoc, hg, Limits.comp_zero,
        Limits.comp_zero]
    obtain ⟨g, rfl⟩ := hj' g h
    obtain ⟨e, he⟩ := hl (s ≫ g) (by rw [← Category.assoc, h₃, Category.assoc, hg])
    have hge : g = l' ≫ inv t ≫ e := by
      rw [← cancel_epi s, ← he, ← Category.assoc s, ← h₄, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [hge, ← Category.assoc, hjl, Limits.zero_comp]
  obtain ⟨g, hg⟩ := hi' (inv b ≫ i) (by
    rw [← cancel_epi a, ← Category.assoc, ← h₁, Category.assoc, IsIso.hom_inv_id_assoc, hui,
      Limits.comp_zero])
  obtain ⟨m, hm⟩ := hj (𝟙 Z - c ≫ g) (by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, h₂, Category.assoc, hg,
      IsIso.hom_inv_id_assoc, sub_self])
  have hr : c ≫ (g + j' ≫ inv s ≫ m) = 𝟙 Z := by
    rw [Preadditive.comp_add, ← Category.assoc c j', ← h₃, Category.assoc, IsIso.hom_inv_id_assoc,
      hm, add_sub_cancel]
  refine ⟨g + j' ≫ inv s ≫ m, hr, sub_eq_zero.1 (hinj _ ?_)⟩
  rw [Preadditive.comp_sub, ← Category.assoc, hr, Category.id_comp, Category.comp_id, sub_self]

end FiveLemma

section Cones

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M N M' N' : Mod A} {W : DerivedCategory A}

/-- The cone of the inclusion into a cone is the suspension, up to homotopy. -/
theorem exists_isIso_coneProj (u : M ⟶ N) :
    ∃ φ : Mod.cone (Mod.coneIncl u) ⟶ Mod.suspension M,
      Mod.coneIncl (Mod.coneIncl u) ≫ φ = Mod.coneProj u ∧ IsIso ((toHomotopy A).map φ) :=
  Mod.exists_isIso_of_split (ι := Mod.coneIncl u) (v := Mod.coneProj u)
    (r := LinearMap.fst A.carrier N.carrier (Fin (p - 1) → M.carrier))
    (σ := (LinearMap.inr A.carrier N.carrier (Fin (p - 1) → M.carrier)).comp
      (LinearMap.snd A.carrier (Mod.zero A).carrier (Fin (p - 1) → M.carrier)))
    (fun _ _ hx => (Submodule.mem_prod.1 hx).1)
    (fun _ _ hx => Submodule.mem_prod.2 ⟨zero_mem _, (Submodule.mem_prod.1 hx).2⟩)
    (fun _ => rfl) (fun _ => Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl)
    (fun x => Prod.ext (add_zero x.1) (zero_add x.2))

/-- The image of zero in the derived category. -/
theorem toDerivedMap_zero : toDerivedMap (0 : M ⟶ N) = 0 :=
  (congrArg (derivedQ A).map ((toHomotopy A).map_zero M N)).trans ((derivedQ A).map_zero _ _)

/-- The image of a negative in the derived category. -/
theorem toDerivedMap_neg (f : M ⟶ N) : toDerivedMap (-f) = -toDerivedMap f :=
  (congrArg (derivedQ A).map (toHomotopy A).map_neg).trans (derivedQ A).map_neg

/-- A morphism of the derived category that kills the inclusion into a cone comes from the
suspension. -/
theorem exists_coneProj_comp (u : M ⟶ N) (x : toDerived (Mod.cone u) ⟶ W)
    (h : toDerivedMap (Mod.coneIncl u) ≫ x = 0) : ∃ y, toDerivedMap (Mod.coneProj u) ≫ y = x := by
  obtain ⟨φ, hφ, hi⟩ := exists_isIso_coneProj u
  obtain ⟨y, hy⟩ : ∃ y : toDerived (Mod.cone (Mod.coneIncl u)) ⟶ W,
      toDerivedMap (Mod.coneIncl (Mod.coneIncl u)) ≫ y = x :=
    exists_coneIncl_comp_eq_derived (Mod.coneIncl u) x h
  have : IsIso (toDerivedMap φ) := inferInstanceAs (IsIso ((derivedQ A).map ((toHomotopy A).map φ)))
  refine ⟨inv (toDerivedMap φ) ≫ y, ?_⟩
  rw [← hφ, toDerivedMap_comp, Category.assoc, IsIso.hom_inv_id_assoc, hy]

/-- In an exact triangle the third morphism is a weak cokernel of the second. -/
theorem exists_comp_of_isExactTriple {X Y Z : DerivedCategory A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {w : Z ⟶ (DerivedCategory.suspension A).obj X} (h : IsExactTriple f g w) (x : Z ⟶ W)
    (hx : g ≫ x = 0) : ∃ y, w ≫ y = x := by
  obtain ⟨M, N, u, a, b, c, -, h₂, h₃⟩ := h
  obtain ⟨y, hy⟩ := exists_coneProj_comp u (c.inv ≫ x) (by
    rw [← cancel_epi b.hom, ← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id_assoc, hx,
      Limits.comp_zero])
  refine ⟨(DerivedCategory.suspension A).map a.hom ≫ (DerivedCategory.suspensionIso M).hom ≫ y, ?_⟩
  rw [← Category.assoc, ← Category.assoc, Category.assoc w, h₃, Category.assoc, hy,
    Iso.hom_inv_id_assoc]

/-- In an exact triangle the second morphism followed by the third is zero. -/
theorem comp_eq_zero_of_isExactTriple {X Y Z : DerivedCategory A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {w : Z ⟶ (DerivedCategory.suspension A).obj X} (h : IsExactTriple f g w) : g ≫ w = 0 := by
  obtain ⟨M, N, u, a, b, c, -, h₂, h₃⟩ := h
  have h₀ : Mod.coneIncl u ≫ Mod.coneProj u = 0 :=
    Mod.hom_ext fun _ => Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl
  have h₁ : toDerivedMap (Mod.coneIncl u) ≫ toDerivedMap (Mod.coneProj u) = 0 := by
    rw [← toDerivedMap_comp, h₀, toDerivedMap_zero]
  rw [← cancel_mono ((DerivedCategory.suspension A).map a.hom ≫
    (DerivedCategory.suspensionIso M).hom), Category.assoc, h₃, ← Category.assoc, h₂,
    Category.assoc, h₁, Limits.comp_zero, Limits.zero_comp]

/-- A morphism followed by the inclusion into its cone is zero in the derived category. -/
theorem toDerivedMap_comp_coneIncl (u : M ⟶ N) :
    toDerivedMap u ≫ toDerivedMap (Mod.coneIncl u) = 0 :=
  ((derivedQ A).map_comp _ _).symm.trans
    ((congrArg (derivedQ A).map (map_comp_map_coneIncl u)).trans ((derivedQ A).map_zero _ _))

/-- A morphism of cones compatible with quasi-isomorphisms of the sources and of the targets is
invertible in the derived category. -/
theorem isIso_of_coneMap {u : M ⟶ N} {u' : M' ⟶ N'} {a : M ⟶ M'} {b : N ⟶ N'} (ha : IsQuasiIso a)
    (hb : IsQuasiIso b) (h₁ : toDerivedMap u ≫ toDerivedMap b = toDerivedMap a ≫ toDerivedMap u')
    {c : Mod.cone u ⟶ Mod.cone u'} (h₂ : Mod.coneIncl u ≫ c = b ≫ Mod.coneIncl u')
    (h₃ : c ≫ Mod.coneProj u' = Mod.coneProj u ≫ Mod.suspensionMap a) : IsIso (toDerivedMap c) := by
  have := isIso_toDerivedMap ha
  have := isIso_toDerivedMap hb
  let S := DerivedCategory.suspension A
  refine isIso_of_weakCokernels (i := toDerivedMap (Mod.coneIncl u))
    (i' := toDerivedMap (Mod.coneIncl u'))
    (j := toDerivedMap (Mod.coneProj u) ≫ (DerivedCategory.suspensionIso M).inv)
    (j' := toDerivedMap (Mod.coneProj u') ≫ (DerivedCategory.suspensionIso M').inv)
    (l := S.map (toDerivedMap (-u))) (l' := S.map (toDerivedMap (-u')))
    (s := S.map (toDerivedMap a)) (t := S.map (toDerivedMap b)) h₁ ?_ ?_ ?_
    (toDerivedMap_comp_coneIncl u) (comp_eq_zero_of_isExactTriple (isExactTriple_rotate u'))
    (fun _ x hx => exists_coneIncl_comp_eq_derived u' x hx) (fun _ x hx => ?_) (fun _ x hx => ?_)
    fun _ x hx => exists_comp_of_isExactTriple (isExactTriple_rotate u) x hx
  · rw [← toDerivedMap_comp, h₂, toDerivedMap_comp]
  · have h : toDerivedMap (Mod.coneProj u) ≫ toDerivedMap (Mod.suspensionMap a) =
        toDerivedMap c ≫ toDerivedMap (Mod.coneProj u') := by
      rw [← toDerivedMap_comp, ← h₃, toDerivedMap_comp]
    exact (congrArg (· ≫ toDerivedMap (Mod.suspensionMap a)) (Category.comp_id _)).trans
      (h.trans (congrArg (toDerivedMap c ≫ ·) (Category.comp_id _)).symm)
  · rw [← S.map_comp, ← S.map_comp, toDerivedMap_neg, toDerivedMap_neg, Preadditive.neg_comp,
      Preadditive.comp_neg, h₁]
  · obtain ⟨y, rfl⟩ := exists_coneProj_comp u x hx
    exact ⟨(DerivedCategory.suspensionIso M).hom ≫ y, by simp⟩
  · obtain ⟨y, rfl⟩ := exists_coneProj_comp u' x hx
    exact ⟨(DerivedCategory.suspensionIso M').hom ≫ y, by simp⟩

/-- A square of p-DG modules that commutes up to homotopy, with quasi-isomorphisms as sides, gives
an isomorphism of the cones in the derived category. -/
theorem nonempty_cone_iso {u : M ⟶ N} {u' : M' ⟶ N'} {a : M ⟶ M'} {b : N ⟶ N'} (ha : IsQuasiIso a)
    (hb : IsQuasiIso b) (h : (toHomotopy A).map (u ≫ b) = (toHomotopy A).map (a ≫ u')) :
    Nonempty (toDerived (Mod.cone u) ≅ toDerived (Mod.cone u')) := by
  obtain ⟨c, h₂, h₃⟩ := exists_coneMap a b h
  have := isIso_of_coneMap ha hb ((toDerivedMap_comp u b).symm.trans
    ((congrArg (derivedQ A).map h).trans (toDerivedMap_comp a u'))) h₂ h₃
  exact ⟨asIso (toDerivedMap c)⟩

end Cones

section Field

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  {φ : AlgHom B A} {F : DerivedCategory B ⥤ DerivedCategory A}

/-- **The induction is computed on resolutions**: if `P → M` is a quasi-isomorphism from an
orthogonal module, the induction takes `M` to `A ⊗_B P`. -/
theorem nonempty_iso_induce (hF : IsInduction φ F) {P M : Mod B} {f : P ⟶ M} (hf : IsQuasiIso f)
    (hP : (quasiIso B).LeftOrthogonal ((toHomotopy B).obj P)) :
    Nonempty (F.obj (toDerived M) ≅ toDerived (P.induce φ)) := by
  obtain ⟨θ, hθ⟩ := hF
  obtain ⟨R, ε, hε, hR⟩ := exists_homotopy_resolution B
  have := isIso_toDerivedMap hf
  have h : IsIso (θ.app ((toHomotopy B).obj P)) :=
    isIso_app_of_leftOrthogonal (W := quasiIso B) (quasiIso B).Q ε hε hR θ hP
  exact ⟨F.mapIso (asIso (toDerivedMap f)).symm ≪≫ @asIso _ _ _ _ _ h⟩

/-- **The induction takes exact triangles to exact triangles.** -/
theorem exists_isExactTriple_of_isInduction (hF : IsInduction φ F) {X Y Z : DerivedCategory B}
    (h : ∃ f g w, IsExactTriple (X := X) (Y := Y) (Z := Z) f g w) :
    ∃ f g w, IsExactTriple (X := F.obj X) (Y := F.obj Y) (Z := F.obj Z) f g w := by
  obtain ⟨M, N, v, ⟨eX⟩, ⟨eY⟩, ⟨eZ⟩⟩ := exists_iso_of_isExactTriple h
  obtain ⟨P, a, -, ha, hP⟩ := exists_resolution M
  obtain ⟨Q, b, -, hb, hQ⟩ := exists_resolution N
  obtain ⟨v', hv⟩ := (hP ((toHomotopy B).map b) ⟨b, hb, rfl⟩).2 ((toHomotopy B).map (a ≫ v))
  obtain ⟨v', rfl⟩ := (toHomotopy B).map_surjective v'
  obtain ⟨e⟩ := nonempty_cone_iso ha hb (((toHomotopy B).map_comp v' b).trans hv)
  obtain ⟨eM⟩ := nonempty_iso_induce hF ha hP
  obtain ⟨eN⟩ := nonempty_iso_induce hF hb hQ
  obtain ⟨eC⟩ := nonempty_iso_induce hF (isQuasiIso_id _) (leftOrthogonal_cone v' hP hQ)
  obtain ⟨i⟩ := nonempty_induce_cone_iso φ v'
  exact exists_isExactTriple (Mod.induceHom φ v') (F.mapIso eX ≪≫ eM) (F.mapIso eY ≪≫ eN)
    (F.mapIso (eZ ≪≫ e.symm) ≪≫ eC ≪≫ (derivedQ A).mapIso ((toHomotopy A).mapIso i))

end Field

end Checks.PDGResolution
