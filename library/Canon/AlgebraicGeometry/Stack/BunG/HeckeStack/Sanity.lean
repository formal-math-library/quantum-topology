import Canon.AlgebraicGeometry.Stack.BunG.HeckeStack

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

section Torsor

variable {Z : Scheme.{u}} {𝒢 : Over Z} [GrpObj 𝒢] {Y : Over Z}

/-- `g·(e, u) = (g e, u)`: the action on `P|_U` is `P`'s action on the first factor.
Catches a trivial (or otherwise wrong) action on `P ×_Y U`, which would make `α` equivariant for
nothing.
Catalogue: rt-con-hecke-stack. -/
theorem Scheme.Torsor.restrict_smul_fst {U : Over Z} (j : U ⟶ Y) (P : Scheme.Torsor 𝒢 Y) :
    ModObj.smul (M := 𝒢) (X := ((Scheme.Torsor.restrict j).obj P).tot) ≫ pullback.fst _ _ =
      (𝒢 ◁ pullback.fst _ _) ≫ ModObj.smul (M := 𝒢) (X := P.tot) :=
  Scheme.Torsor.restrictModObj_smul_fst j P

/-- Degenerate case `U = Y`: restriction along the identity maps onto `P` equivariantly over `Y`
by the first projection `P ×_Y Y → P`. Catches a wrong action on `P|_U` or a restriction that
forgets equivariance.
Catalogue: rt-con-hecke-stack. -/
theorem Scheme.Torsor.exists_restrict_id_hom (P : Scheme.Torsor 𝒢 Y) :
    ∃ f : (Scheme.Torsor.restrict (𝟙 Y)).obj P ⟶
        ({ tot := P.tot, modObj := P.modObj, proj := P.proj, smul_proj := P.smul_proj } :
          Scheme.EquivariantOver 𝒢 Y), f.hom = pullback.fst _ _ :=
  ⟨{ hom := pullback.fst _ _, isModHom := ⟨Scheme.Torsor.restrictModObj_smul_fst _ _⟩
     hom_proj := pullback.condition.trans (Category.comp_id _) }, rfl⟩

/-- A `𝒢`-space over `U` has its action over `U` (`g e` lies over the same point as `e`).
Catches a carrier that records an action on `E` unrelated to the map `E → U`.
Catalogue: rt-con-hecke-stack. -/
theorem Scheme.EquivariantOver.smul_comp_proj {U : Over Z} (E : Scheme.EquivariantOver 𝒢 U) :
    ModObj.smul (M := 𝒢) (X := E.tot) ≫ E.proj = snd 𝒢 E.tot ≫ E.proj :=
  E.smul_proj

/-- `α` of a point of `H^x_G(T)` is `𝒢`-equivariant: an isomorphism of `𝒢`-spaces over `U`
intertwines the actions. Catches morphisms of `𝒢`-spaces that are not required equivariant.
Catalogue: rt-con-hecke-stack. -/
theorem Scheme.EquivariantOver.smul_iso_hom {U : Over Z} {E F : Scheme.EquivariantOver 𝒢 U}
    (e : E ≅ F) : ModObj.smul (M := 𝒢) (X := E.tot) ≫ e.hom.hom =
      (𝒢 ◁ e.hom.hom) ≫ ModObj.smul (M := 𝒢) (X := F.tot) :=
  IsModHom.smul_hom

end Torsor

section Graph

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S}

/-- The graph of `x` is a section of `X_T → T`. Catches a graph into the wrong factor
(`X ×_S T` without the symmetry).
Catalogue: rt-con-hecke-stack. -/
theorem pullbackGraph_fst (x : T ⟶ Over.mk p) :
    pullbackGraph x ≫ pullback.fst T.hom p = 𝟙 T.left := by
  simp only [pullbackGraph, Drinfeld.graph, Category.assoc, pullbackSymmetry_hom_comp_fst,
    pullback.lift_snd]

/-- The graph of `x`, followed by `X_T → X`, is `x`. Catches a graph of another point.
Catalogue: rt-con-hecke-stack. -/
theorem pullbackGraph_snd (x : T ⟶ Over.mk p) :
    pullbackGraph x ≫ pullback.snd T.hom p = x.left := by
  simp only [pullbackGraph, Drinfeld.graph, Category.assoc, pullbackSymmetry_hom_comp_snd,
    pullback.lift_fst]

/-- For `X → S` separated the graph is closed (a section of the separated `X_T → T`). -/
theorem isClosed_range_pullbackGraph [IsSeparated p] (x : T ⟶ Over.mk p) :
    IsClosed (Set.range (pullbackGraph x)) := by
  have : IsSeparated (pullback.fst T.hom p) := inferInstance
  have : IsClosedImmersion (pullbackGraph x ≫ pullback.fst T.hom p) := by
    rw [pullbackGraph_fst]; infer_instance
  have := IsClosedImmersion.of_comp (pullbackGraph x) (pullback.fst T.hom p)
  exact (pullbackGraph x).isClosedEmbedding.isClosed_range

end Graph

section PullbackMap

/-- Conjugating a square of `pullback.map`s by inverses (third maps equal to `𝟙`). -/
theorem pullback.map_inv_comp_eq {Z : Scheme.{u}} {A A' D D' B C : Over Z} {a : A ⟶ C}
    {a' : A' ⟶ C} {d : D ⟶ C} {d' : D' ⟶ C} {g : B ⟶ C} (φ : A ⟶ A') (ψ : D ⟶ D') [IsIso φ]
    [IsIso ψ] (i i' : C ⟶ C) (hi : i = 𝟙 C) (hi' : i' = 𝟙 C)
    {αA : pullback a g ⟶ pullback d g} {αA' : pullback a' g ⟶ pullback d' g}
    {e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈}
    (h : pullback.map a g a' g φ (𝟙 B) i e₁ e₂ ≫ αA' = αA ≫ pullback.map d g d' g ψ (𝟙 B) i e₃ e₄) :
    pullback.map a' g a g (inv φ) (𝟙 B) i' e₅ e₆ ≫ αA =
      αA' ≫ pullback.map d' g d g (inv ψ) (𝟙 B) i' e₇ e₈ := by
  subst hi hi'
  have hφ : pullback.map a' g a g (inv φ) (𝟙 B) (𝟙 C) e₅ e₆ =
      inv (pullback.map a g a' g φ (𝟙 B) (𝟙 C) e₁ e₂) := by
    apply IsIso.eq_inv_of_hom_inv_id
    apply pullback.hom_ext <;>
      simp only [pullback.map, Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
        Limits.pullback.lift_fst_assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  have hψ : pullback.map d' g d g (inv ψ) (𝟙 B) (𝟙 C) e₇ e₈ =
      inv (pullback.map d g d' g ψ (𝟙 B) (𝟙 C) e₃ e₄) := by
    apply IsIso.eq_inv_of_hom_inv_id
    apply pullback.hom_ext <;>
      simp only [pullback.map, Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
        Limits.pullback.lift_fst_assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  rw [hφ, hψ, IsIso.inv_comp_eq, reassoc_of% h, IsIso.hom_inv_id, Category.comp_id]

end PullbackMap

namespace Bun

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢] {T : Over S}

/-- Non-instance: no point of the graph `Γ_x` lies in `U`, the modification happens at `x`.
Catches `U = X_T` (an `α` defined everywhere, no modification at all).
Catalogue: rt-con-hecke-stack. -/
theorem graph_not_mem_graphComplement (x : T ⟶ Over.mk p) (t : T.left) :
    pullbackGraph x t ∉ graphComplement x := fun h ↦
  (show pullbackGraph x t ∉ closure (Set.range (pullbackGraph x)) from h)
    (subset_closure ⟨t, rfl⟩)

/-- For `X → S` separated, `U` is exactly `X_T ∖ Γ_x`. Catches a `U` punctured too little
(`X_T`) or too much.
Catalogue: rt-con-hecke-stack. -/
theorem coe_graphComplement [IsSeparated p] (x : T ⟶ Over.mk p) :
    (graphComplement x : Set ((Over.pullback p).obj T).left) = (Set.range (pullbackGraph x))ᶜ :=
  show (closure (Set.range (pullbackGraph x)))ᶜ = _ by
    rw [(isClosed_range_pullbackGraph x).closure_eq]

/-- Modifications are reversible: `(P₁, P₂, α) ↦ (P₂, P₁, α⁻¹)`. Catches `α` a mere morphism of
restrictions rather than an isomorphism.
Catalogue: rt-con-hecke-stack. -/
theorem HeckeAt.exists_symm {x : T ⟶ Over.mk p} (z : HeckeAt p 𝒢 T x) :
    ∃ z' : HeckeAt p 𝒢 T x, z'.left = z.right ∧ z'.right = z.left :=
  ⟨⟨z.right, z.left, Groupoid.inv z.hom⟩, rfl, rfl⟩

/-- Degenerate: the trivial modification `(P, P, 𝟙)` at any point `x`, the unit of `Hecke` over
`Bun_G`. Catches a carrier that requires `P₁ ≠ P₂` or a nontrivial modification.
Catalogue: rt-con-hecke-stack. -/
theorem HeckeAt.exists_refl (x : T ⟶ Over.mk p)
    (P : Core (Scheme.Torsor 𝒢 ((Over.pullback p).obj T))) :
    ∃ z : HeckeAt p 𝒢 T x, z.left = P ∧ z.right = P :=
  ⟨⟨P, P, 𝟙 _⟩, rfl, rfl⟩

/-- `U ↪ X_T` is a monomorphism (an open immersion). -/
instance mono_awayGraph (x : T ⟶ Over.mk p) : Mono (awayGraph x) :=
  (Over.forget _).mono_of_mono_map (by dsimp [awayGraph]; infer_instance)

variable [IsSeparated p]

/-- `s` is constant on the fibre `H_G(T)`: a morphism of `H_G` over `𝟙_T` joins two points with
the same `x`, so every morphism over the identity lies in one `H^x_G(T)`. Catches a morphism
condition that drops `x' = x ∘ f` (modifications at different points identified).
Catalogue: rt-con-hecke-stack. -/
theorem Hecke.Hom.support_eq_of_base_eq_id {x y : T ⟶ Over.mk p} {P : HeckeAt p 𝒢 T x}
    {Q : HeckeAt p 𝒢 T y} (f : (⟨T, x, P⟩ : Hecke p 𝒢) ⟶ ⟨T, y, Q⟩) (hf : f.base = 𝟙 T) :
    x = y := by
  have h := f.x_comp
  rw [hf, Category.id_comp] at h
  exact h.symm

/-- `H_G` is fibred in groupoids over `Sch/S`: a morphism over `𝟙_T` is an isomorphism (its maps of
torsors are invertible, the inverses are equivariant and again carry `α` to `α'`). Catches
morphisms of `H_G` whose torsor maps need not be cartesian (mere maps `P_i' → P_i`), so that
`H_G(T)` is a category rather than the groupoid of `T`-points.
Catalogue: rt-con-hecke-stack. -/
theorem Hecke.Hom.isIso_of_base_eq_id {x y : T ⟶ Over.mk p} {P : HeckeAt p 𝒢 T x}
    {Q : HeckeAt p 𝒢 T y} (f : (⟨T, x, P⟩ : Hecke p 𝒢) ⟶ ⟨T, y, Q⟩) (hf : f.base = 𝟙 T) :
    IsIso f := by
  obtain rfl := Hecke.Hom.support_eq_of_base_eq_id f hf
  have hm : IsIso ((Over.pullback p).map f.base) := by rw [hf]; infer_instance
  have hl : IsIso f.left := f.isPullback_left.isIso_fst_of_isIso
  have hr : IsIso f.right := f.isPullback_right.isIso_fst_of_isIso
  have : IsModHom 𝒢 (asIso f.left).hom := inferInstanceAs (IsModHom 𝒢 f.left)
  have : IsModHom 𝒢 (asIso f.right).hom := inferInstanceAs (IsModHom 𝒢 f.right)
  have : IsModHom 𝒢 (inv f.left) := inferInstanceAs (IsModHom 𝒢 (asIso f.left).inv)
  have : IsModHom 𝒢 (inv f.right) := inferInstanceAs (IsModHom 𝒢 (asIso f.right).inv)
  obtain ⟨g, hg, e⟩ := f.restricts
  obtain rfl : g = 𝟙 _ := by
    rw [hf, CategoryTheory.Functor.map_id, Category.comp_id] at hg
    exact ((cancel_mono (awayGraph x)).1 (hg.symm.trans (Category.id_comp _).symm))
  have hg' : awayGraph x ≫ (Over.pullback p).map (𝟙 T) = 𝟙 _ ≫ awayGraph x := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  let g : (⟨T, x, Q⟩ : Hecke p 𝒢) ⟶ ⟨T, x, P⟩ :=
    { base := 𝟙 T
      x_comp := Category.id_comp _
      left := inv f.left
      right := inv f.right
      isPullback_left := IsPullback.of_horiz_isIso ⟨by
        rw [CategoryTheory.Functor.map_id, Category.comp_id, IsIso.inv_comp_eq,
          f.isPullback_left.w, hf, CategoryTheory.Functor.map_id, Category.comp_id]⟩
      isPullback_right := IsPullback.of_horiz_isIso ⟨by
        rw [CategoryTheory.Functor.map_id, Category.comp_id, IsIso.inv_comp_eq,
          f.isPullback_right.w, hf, CategoryTheory.Functor.map_id, Category.comp_id]⟩
      restricts := ⟨𝟙 _, hg', pullback.map_inv_comp_eq f.left f.right _ _
        (by rw [hf, CategoryTheory.Functor.map_id]) (CategoryTheory.Functor.map_id _ _) e⟩ }
  refine ⟨⟨g, ?_, ?_⟩⟩
  · exact Hecke.Hom.ext (show f.base ≫ 𝟙 T = 𝟙 T by rw [hf, Category.comp_id])
      (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)
  · exact Hecke.Hom.ext (show 𝟙 T ≫ f.base = 𝟙 T by rw [hf, Category.comp_id])
      (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)

/-- A morphism of `H_G` over `𝟙_T` between points at `x` is a morphism of the fibre `H^x_G(T)`
with the same torsor maps: its maps `P₁ → Q₁`, `P₂ → Q₂` carry `α_P` to `α_Q` on `U`. Catches
morphisms of `H_G` that are pairs of maps of `Bun_G` ignoring `α` (any pair of torsor
automorphisms would then be a morphism).
Catalogue: rt-con-hecke-stack. -/
theorem Hecke.Hom.exists_heckeAt_hom {x : T ⟶ Over.mk p} {P Q : HeckeAt p 𝒢 T x}
    (f : (⟨T, x, P⟩ : Hecke p 𝒢) ⟶ ⟨T, x, Q⟩) (hf : f.base = 𝟙 T) :
    ∃ φ : P ⟶ Q, φ.left.iso.hom.hom = f.left ∧ φ.right.iso.hom.hom = f.right := by
  have hm : IsIso ((Over.pullback p).map f.base) := by rw [hf]; infer_instance
  have hl : IsIso f.left := f.isPullback_left.isIso_fst_of_isIso
  have hr : IsIso f.right := f.isPullback_right.isIso_fst_of_isIso
  have wl : f.left ≫ Q.left.of.proj = P.left.of.proj := by
    rw [f.isPullback_left.w, hf, CategoryTheory.Functor.map_id, Category.comp_id]
  have wr : f.right ≫ Q.right.of.proj = P.right.of.proj := by
    rw [f.isPullback_right.w, hf, CategoryTheory.Functor.map_id, Category.comp_id]
  have : IsModHom 𝒢 (asIso f.left).hom := inferInstanceAs (IsModHom 𝒢 f.left)
  have : IsModHom 𝒢 (asIso f.right).hom := inferInstanceAs (IsModHom 𝒢 f.right)
  have : IsModHom 𝒢 (inv f.left) := inferInstanceAs (IsModHom 𝒢 (asIso f.left).inv)
  have : IsModHom 𝒢 (inv f.right) := inferInstanceAs (IsModHom 𝒢 (asIso f.right).inv)
  let eL : P.left.of ≅ Q.left.of :=
    { hom := ⟨f.left, wl⟩, inv := ⟨inv f.left, by rw [IsIso.inv_comp_eq, wl]⟩
      hom_inv_id := Scheme.Torsor.Hom.ext (IsIso.hom_inv_id _)
      inv_hom_id := Scheme.Torsor.Hom.ext (IsIso.inv_hom_id _) }
  let eR : P.right.of ≅ Q.right.of :=
    { hom := ⟨f.right, wr⟩, inv := ⟨inv f.right, by rw [IsIso.inv_comp_eq, wr]⟩
      hom_inv_id := Scheme.Torsor.Hom.ext (IsIso.hom_inv_id _)
      inv_hom_id := Scheme.Torsor.Hom.ext (IsIso.inv_hom_id _) }
  obtain ⟨g, hg, e⟩ := f.restricts
  obtain rfl : g = 𝟙 _ := by
    rw [hf, CategoryTheory.Functor.map_id, Category.comp_id] at hg
    exact ((cancel_mono (awayGraph x)).1 (hg.symm.trans (Category.id_comp _).symm))
  refine ⟨⟨⟨eL⟩, ⟨eR⟩, ?_⟩, rfl, rfl⟩
  apply CoreHom.ext
  apply Iso.ext
  apply Scheme.EquivariantOver.Hom.ext
  exact e

/-- `h←` is the FIRST torsor `P₁` of `(T, x, P₁, P₂, α)`. Catches `h←` and `h→` swapped.
Catalogue: rt-con-hecke-stack. -/
theorem Hecke.hLeft_torsor (a : Hecke p 𝒢) :
    (Hecke.hLeft.obj a).torsor = a.pt.left.of := rfl

/-- `h→` is the SECOND torsor `P₂` of `(T, x, P₁, P₂, α)`. Catches `h←` and `h→` swapped.
Catalogue: rt-con-hecke-stack. -/
theorem Hecke.hRight_torsor (a : Hecke p 𝒢) :
    (Hecke.hRight.obj a).torsor = a.pt.right.of := rfl

/-- At a point `a` of `H_G`, `h←(a)` and `h→(a)` agree off the graph of `s(a)`: `α` goes from the
restriction of `h←(a)` to that of `h→(a)`. Catches swapped `h←`/`h→` or a wrong `U`.
Catalogue: rt-con-hecke-stack. -/
theorem Hecke.nonempty_restrict_iso (a : Hecke p 𝒢) :
    Nonempty ((Scheme.Torsor.restrict (awayGraph (Hecke.supp.obj a).hom)).obj
        (Hecke.hLeft.obj a).torsor ≅
      (Scheme.Torsor.restrict (awayGraph (Hecke.supp.obj a).hom)).obj
        (Hecke.hRight.obj a).torsor) :=
  ⟨CoreHom.iso a.pt.hom⟩

/-- Degenerate: the identity modification `(P, P, 𝟙)` is a point of `H_G` over `(P, x)` under both
`h←` and `(h→, s)`. Catches a carrier with no trivial modification.
Catalogue: rt-con-hecke-stack. -/
theorem Hecke.exists_trivial (x : T ⟶ Over.mk p)
    (P : Scheme.Torsor 𝒢 ((Over.pullback p).obj T)) :
    ∃ a : Hecke p 𝒢, Hecke.supp.obj a = Over.mk x ∧ Hecke.hLeft.obj a = ⟨T, P⟩ ∧
      Hecke.hRight.obj a = ⟨T, P⟩ :=
  ⟨⟨T, x, ⟨⟨P⟩, ⟨P⟩, 𝟙 _⟩⟩, rfl, rfl, rfl⟩

/-- A morphism `f` of `H_G` carries `α'` to `α`: on `U' → U`, `f_left|_{U'} ≫ α = α' ≫
f_right|_{U'}`. Catches morphisms of `H_G` that are pairs of maps of `Bun_G` ignoring `α`.
Catalogue: rt-con-hecke-stack. -/
theorem Hecke.Hom.exists_restrict_comm {a b : Hecke p 𝒢} (f : Hecke.Hom a b) :
    ∃ (g : _ ⟶ _) (hg : awayGraph a.x ≫ (Over.pullback p).map f.base = g ≫ awayGraph b.x),
      pullback.map a.pt.left.of.proj (awayGraph a.x) b.pt.left.of.proj (awayGraph b.x) f.left g _
          f.isPullback_left.w.symm hg ≫ b.pt.hom.iso.hom.hom =
        a.pt.hom.iso.hom.hom ≫ pullback.map a.pt.right.of.proj (awayGraph a.x)
          b.pt.right.of.proj (awayGraph b.x) f.right g _ f.isPullback_right.w.symm hg :=
  f.restricts

end Bun

namespace Laumon

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S} {Ω : X.Modules} {n : ℕ}

/-- `''h←(x, M, M', β, s') = (M, β ∘ s')`: the section is `s'`, then `M' ≅ M'`, then
`β`.
Catches `''h←` returning `(M', s')` or forgetting the section.
Catalogue: rt-con-hecke-correspondence-pulled-back-bun-n. -/
theorem HeckeBunPrime.hLeftPrime_hom (z : HeckeBunPrime p T Ω n) :
    (HeckeBunPrime.hLeftPrime.obj z).hom =
      z.left.of.obj.hom ≫ (CoreHom.iso z.hom).hom.hom ≫ z.right.emb := rfl

/-- `''h←(z)` is a colength-`1` upper modification of `''h→(z) = (M', s')` carrying the
section: `s'` followed by `M' ≅ M' ↪ M` is the section of `''h←(z)`. Catches `''h←` landing on
`M'`.
Catalogue: rt-con-hecke-correspondence-pulled-back-bun-n. -/
theorem HeckeBunPrime.exists_upperModification_hLeftPrime (z : HeckeBunPrime p T Ω n) :
    ∃ (e : z.left.of.obj.right.obj ≅ z.right.sub)
      (β : z.right.sub ⟶ (HeckeBunPrime.hLeftPrime.obj z).right.obj),
      Mono β ∧ IsTorsionFamily p T (fun _ ↦ 1) (cokernel β) ∧
        z.left.of.obj.hom ≫ e.hom ≫ β = (HeckeBunPrime.hLeftPrime.obj z).hom :=
  ⟨(ObjectProperty.ι _).mapIso (CoreHom.iso z.hom), z.right.emb, z.right.emb_mono,
    z.right.quot, rfl⟩

/-- The modification `β : M' ↪ M` of a point of `Bun'_n ×_{Bun_n} H^1_n` has colength `1`.
Catches `H^d_n` for `d ≠ 1` in the fibre product.
Catalogue: rt-con-hecke-correspondence-pulled-back-bun-n. -/
theorem HeckeBunPrime.colength_one (z : HeckeBunPrime p T Ω n) :
    IsTorsionFamily p T (fun _ ↦ 1) (cokernel z.right.emb) :=
  z.right.quot

/-- The fibre product is along `M'`: the bundle of `''h→(z)` is isomorphic to `M'`. Catches a
fibre product along FGV's `h←` (the larger sheaf `M`).
Catalogue: rt-con-hecke-correspondence-pulled-back-bun-n. -/
theorem HeckeBunPrime.nonempty_iso_sub (z : HeckeBunPrime p T Ω n) :
    Nonempty (z.left.of.obj.right.obj ≅ z.right.sub) :=
  ⟨(ObjectProperty.ι _).mapIso (CoreHom.iso z.hom)⟩

/-- `''h←` lies over `h←`, maps included: forgetting the section of `''h←(z)` gives `h←` of the
modification `z.right`, `(x, M, M', β, s') ↦ M`, as an equality of functors into rank-`n`
bundles. Catches `''h←` landing on `M'` (FGV's `h→`) or acting wrongly on morphisms.
Catalogue: rt-con-hecke-correspondence-pulled-back-bun-n. -/
theorem HeckeBunPrime.hLeftPrime_comp_proj :
    HeckeBunPrime.hLeftPrime (p := p) (T := T) (Ω := Ω) (n := n) ⋙ StructuredArrow.proj _ _ =
      Comma.snd _ _ ⋙ LowerModification.hRight ⋙ Core.inclusion _ :=
  rfl

/-- The section `β ∘ s'` of `''h←(z)` is a monomorphism of sheaves whenever `s'` is (`β` is a
monomorphism and `M' ≅ M'`). Catches a section not composed with the injective `β` (for instance
`0`, or a map through the cokernel of `β`).
Catalogue: rt-con-hecke-correspondence-pulled-back-bun-n. -/
theorem HeckeBunPrime.mono_hLeftPrime_hom (z : HeckeBunPrime p T Ω n)
    (h : Mono z.left.of.obj.hom) : Mono (HeckeBunPrime.hLeftPrime.obj z).hom := by
  have hi : Mono ((ObjectProperty.ι _).mapIso (CoreHom.iso z.hom)).hom := inferInstance
  exact mono_comp' h (mono_comp' hi z.right.emb_mono)

end Laumon

end AlgebraicGeometry

namespace HeckeStackSanity

open AlgebraicGeometry AlgebraicGeometry.Laumon

/-- The free sheaf of modules on the empty type is zero. -/
theorem isZero_free_empty {Y : Scheme.{u}} :
    IsZero (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 0))) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun i ↦ i.down.elim0

/-- A locally free sheaf of rank `0` is zero. -/
theorem isZero_of_isLocallyFreeWithRank_zero {Y : Scheme.{u}} {M : Y.Modules}
    (h : IsLocallyFreeWithRank (fun _ ↦ 0) M) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  refine TopCat.Presheaf.section_ext ⟨M.presheaf, by exact M.isSheaf⟩ U _ _ fun y hy ↦ ?_
  obtain ⟨V, ι, hι, ⟨v, rfl⟩, ⟨e⟩⟩ := h y
  have hz : IsZero (M.restrict ι) := isZero_free_empty.of_iso e
  have h0 : ∀ x : Γ(M.restrict ι, ι ⁻¹ᵁ U), x = 0 := fun x ↦ by
    have h1 := congr(Scheme.Modules.Hom.app $(hz.eq_of_src (𝟙 _) 0) (ι ⁻¹ᵁ U) x)
    erw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h1
    exact h1
  have hv : ι v ∈ ι ''ᵁ ι ⁻¹ᵁ U := ⟨v, hy, rfl⟩
  rw [← M.presheaf.germ_res (homOfLE (ι.image_preimage_le U)) _ hv]
  simp only [ConcreteCategory.comp_apply]
  exact congrArg _ ((h0 _).trans (h0 _).symm)

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S}

/-- The zero sheaf is a torsion family of no length `ℓ ≥ 1` at a point of `T`. -/
theorem not_isTorsionFamily_of_isZero {len : T.left → ℕ} {M : (family p T).Modules}
    (hM : IsZero M) (t : T.left) (ht : len t ≠ 0) : ¬ IsTorsionFamily p T len M := by
  rintro ⟨-, -, h⟩
  obtain ⟨V, ι, hι, ⟨v, -⟩, ⟨e⟩⟩ := h t
  have hz : IsZero (SheafOfModules.free (R := V.ringCatSheaf) (ULift.{u} (Fin (len t)))) :=
    (Functor.map_isZero (Scheme.Modules.restrictFunctor ι)
      (Functor.map_isZero _ hM)).of_iso e.symm
  have hu : IsZero (SheafOfModules.unit V.ringCatSheaf) := by
    let i : ULift.{u} (Fin (len t)) := ULift.up ⟨0, Nat.pos_of_ne_zero ht⟩
    have : IsSplitMono (SheafOfModules.ιFree (R := V.ringCatSheaf) i) :=
      ⟨⟨⟨Sigma.desc fun _ ↦ 𝟙 _, Sigma.ι_desc _ _⟩⟩⟩
    exact hz.of_mono (SheafOfModules.ιFree i)
  have : Nonempty (⊤ : V.Opens) := ⟨⟨v, trivial⟩⟩
  have h1 := congr(Scheme.Modules.Hom.app $(hu.eq_of_src
    (𝟙 (SheafOfModules.unit V.ringCatSheaf : V.Modules)) 0) ⊤ (1 : Γ(V, ⊤)))
  erw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h1
  exact one_ne_zero (α := Γ(V, ⊤)) h1

/-- Degenerate: over a nonempty `T` there is no point of `Bun'_0 ×_{Bun_0} H^1_0` (a rank-`0`
bundle is zero, and has no colength-`1` modification). Catches a fibre product along `H^0_n`
(no modification) or with the rank condition dropped.
Catalogue: rt-con-hecke-correspondence-pulled-back-bun-n. -/
theorem isEmpty_heckeBunPrime_zero [Nonempty T.left] {Ω : X.Modules} :
    IsEmpty (HeckeBunPrime p T Ω 0) :=
  ⟨fun z ↦ not_isTorsionFamily_of_isZero
    (IsZero.of_epi (cokernel.π z.right.emb)
      (isZero_of_isLocallyFreeWithRank_zero z.right.sheaf_rank))
    (Classical.arbitrary T.left) one_ne_zero z.right.quot⟩

end HeckeStackSanity

