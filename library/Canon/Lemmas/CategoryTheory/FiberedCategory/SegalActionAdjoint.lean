import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionSpan

/-!
# Adjoints on the fibres of a functor that commutes with an action

Let `F : 𝒳 ⥤ 𝒩` be a functor over `𝒜` that preserves cocartesian arrows, between categories with
Segal's condition along certain arrows `t : d ⟶ o`, and let `G` be right adjoint to the functor of
the fibres over `o`.  A right adjoint of the functor of the fibres over `d` is then given by pairs:
its counit lies over isomorphisms of `𝒜` and the arrow that the counits induce along `t` is
cocartesian.  Along any other arrow `s : d ⟶ o` the induced arrow is cocartesian when the mate for
the action along `s` and `t` is invertible.  Dually for left adjoints.

## Main results

* `CategoryTheory.SegalAction.LinearHom.isIso_map_counit`: counits lie over isomorphisms.
* `CategoryTheory.SegalAction.LinearHom.isStronglyCocartesian_of_counit`: along `t`.
* `CategoryTheory.SegalAction.LinearHom.isStronglyCocartesian_of_isIso_mate`: along `s`.
* `CategoryTheory.SegalAction.LinearHom.isIso_map_unit`,
  `CategoryTheory.SegalAction.LinearHom.exists_cotranspose`,
  `CategoryTheory.SegalAction.LinearHom.exists_isStronglyCocartesian_of_isIso_leftMate`: left
  adjoints.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.SegalAction.LinearHom

open CategoryTheory.Functor Category IsHomLift

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  (hr : IsTensored q r o T) (hr' : IsTensored q r' o T) (F : LinearHom q r r')

/-- The image of an object lies over the same object of the base. -/
theorem obj_map_eq (x : 𝒳) : (r' ⋙ q).obj (F.toFunctor.obj x) = (r ⋙ q).obj x :=
  haveI := F.isHomLift_overIso x
  domain_eq q (𝟙 (q.obj (r.obj x))) (F.overIso.hom.app x)

section Right

variable {G : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o} (adj : F.fibreFunctor ⊣ G)
include hr

/-- An arrow into a value of the right adjoint is determined by its adjunct. -/
theorem eq_of_map_comp_counit {x : 𝒳} {R : 𝒟} (f : R ⟶ o) {m : (r' ⋙ q).Fiber o}
    (u u' : x ⟶ Fiber.fiberInclusion.obj (G.obj m)) [(r ⋙ q).IsHomLift f u]
    [(r ⋙ q).IsHomLift f u']
    (h : F.toFunctor.map u ≫ Fiber.fiberInclusion.map (adj.counit.app m) =
      F.toFunctor.map u' ≫ Fiber.fiberInclusion.map (adj.counit.app m)) : u = u' := by
  obtain ⟨y, φ, hφ⟩ := hr.exists_cocartesian' x (domain_eq (r ⋙ q) f u) f
  let y₀ : (r ⋙ q).Fiber o := Fiber.mk (codomain_eq (r ⋙ q) f φ)
  let au := IsStronglyCocartesian.map (r ⋙ q) f φ (g := 𝟙 o) (comp_id f).symm u
  let au' := IsStronglyCocartesian.map (r ⋙ q) f φ (g := 𝟙 o) (comp_id f).symm u'
  let a : y₀ ⟶ G.obj m := ⟨au, inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 o) au)⟩
  let a' : y₀ ⟶ G.obj m := ⟨au', inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 o) au')⟩
  have ha : φ ≫ au = u := IsStronglyCocartesian.fac (r ⋙ q) f φ (comp_id f).symm u
  have ha' : φ ≫ au' = u' := IsStronglyCocartesian.fac (r ⋙ q) f φ (comp_id f).symm u'
  suffices a = a' by
    rw [← ha, ← ha', show au = au' from congrArg Subtype.val this]
  refine (adj.homEquiv _ _).symm.injective ?_
  rw [adj.homEquiv_counit, adj.homEquiv_counit]
  have := F.map_cocartesian f φ hφ
  have hl := fun b : y₀ ⟶ G.obj m => (F.fibreFunctor.map b ≫ adj.counit.app m).2
  refine Fiber.hom_ext (@IsStronglyCocartesian.ext _ _ _ _ (r' ⋙ q) _ _ _ _ f
    (F.toFunctor.map φ) _ _ _ (𝟙 o) _ _ (hl a) (hl a') ?_)
  let εm : F.toFunctor.obj (Fiber.fiberInclusion.obj (G.obj m)) ⟶ Fiber.fiberInclusion.obj m :=
    Fiber.fiberInclusion.map (adj.counit.app m)
  change F.toFunctor.map φ ≫ F.toFunctor.map au ≫ εm =
    F.toFunctor.map φ ≫ F.toFunctor.map au' ≫ εm
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ha, ha']
  exact h

/-- An arrow out of an image into an object over `o` has an adjunct. -/
theorem exists_map_comp_counit {x : 𝒳} {R : 𝒟} (f : R ⟶ o) {m : (r' ⋙ q).Fiber o}
    (w : F.toFunctor.obj x ⟶ Fiber.fiberInclusion.obj m) [(r' ⋙ q).IsHomLift f w] :
    ∃ u : x ⟶ Fiber.fiberInclusion.obj (G.obj m), (r ⋙ q).IsHomLift f u ∧
      F.toFunctor.map u ≫ Fiber.fiberInclusion.map (adj.counit.app m) = w := by
  obtain ⟨y, φ, hφ⟩ := hr.exists_cocartesian' x
    ((F.obj_map_eq x).symm.trans (domain_eq (r' ⋙ q) f w)) f
  let y₀ : (r ⋙ q).Fiber o := Fiber.mk (codomain_eq (r ⋙ q) f φ)
  have := F.map_cocartesian f φ hφ
  let aw := IsStronglyCocartesian.map (r' ⋙ q) f (F.toFunctor.map φ) (g := 𝟙 o) (comp_id f).symm w
  let w₀ : F.fibreFunctor.obj y₀ ⟶ m := ⟨aw, inferInstanceAs ((r' ⋙ q).IsHomLift (𝟙 o) aw)⟩
  let a : y₀ ⟶ G.obj m := adj.homEquiv y₀ m w₀
  let au : y ⟶ Fiber.fiberInclusion.obj (G.obj m) := Fiber.fiberInclusion.map a
  have : (r ⋙ q).IsHomLift (𝟙 o) au := a.2
  refine ⟨φ ≫ au, by rw [← comp_id f]; infer_instance, ?_⟩
  let εm : F.toFunctor.obj (Fiber.fiberInclusion.obj (G.obj m)) ⟶ Fiber.fiberInclusion.obj m :=
    Fiber.fiberInclusion.map (adj.counit.app m)
  change F.toFunctor.map (φ ≫ au) ≫ εm = w
  rw [Functor.map_comp, assoc]
  have e : F.fibreFunctor.map a ≫ adj.counit.app m = w₀ :=
    (adj.homEquiv_counit y₀ m a).symm.trans ((adj.homEquiv y₀ m).symm_apply_apply w₀)
  refine (congrArg (F.toFunctor.map φ ≫ ·) (congrArg Fiber.fiberInclusion.map e)).trans ?_
  exact IsStronglyCocartesian.fac (r' ⋙ q) f (F.toFunctor.map φ) (comp_id f).symm w

variable {d : 𝒟} {Gd : (r' ⋙ q).Fiber d ⥤ (r ⋙ q).Fiber d}
  (adjd : F.fibreFunctor ⊣ Gd) (t : d ⟶ o) (ht : T t) (n : (r' ⋙ q).Fiber d)
  {mn : (r' ⋙ q).Fiber o} (c : Fiber.fiberInclusion.obj n ⟶ Fiber.fiberInclusion.obj mn)
  [(r' ⋙ q).IsStronglyCocartesian t c]

include hr' adj ht in
/-- The value at `n` of a right adjoint on the fibres over `d` is the pair of `r' n` and of the
value at the pushforward: its counit lies over an isomorphism and it has a cocartesian arrow
compatible with the counits. -/
theorem exists_transpose : IsIso (r'.map (Fiber.fiberInclusion.map (adjd.counit.app n))) ∧
    ∃ g : Fiber.fiberInclusion.obj (Gd.obj n) ⟶ Fiber.fiberInclusion.obj (G.obj mn),
      (r ⋙ q).IsStronglyCocartesian t g ∧
      F.toFunctor.map g ≫ Fiber.fiberInclusion.map (adj.counit.app mn) =
        Fiber.fiberInclusion.map (adjd.counit.app n) ≫ c := by
  let εd : F.toFunctor.obj (Fiber.fiberInclusion.obj (Gd.obj n)) ⟶ Fiber.fiberInclusion.obj n :=
    Fiber.fiberInclusion.map (adjd.counit.app n)
  let εo : F.toFunctor.obj (Fiber.fiberInclusion.obj (G.obj mn)) ⟶ Fiber.fiberInclusion.obj mn :=
    Fiber.fiberInclusion.map (adj.counit.app mn)
  have hεd : (r' ⋙ q).IsHomLift (𝟙 d) εd := (adjd.counit.app n).2
  obtain ⟨Y, η, α, hη, hα⟩ := hr.exists_pair t ht (r'.obj (Fiber.fiberInclusion.obj n)) n.2
    (G.obj mn)
  let Y₀ : (r ⋙ q).Fiber d := Fiber.mk (domain_eq (r ⋙ q) t η)
  have hY := F.isHomLift_app Y Y₀.2
  have hgm : (r' ⋙ q).IsHomLift (𝟙 d ≫ t)
      (F.toFunctor.map η ≫ εo) := by
    have := F.isHomLift_map t η
    have h₁ : (r' ⋙ q).IsHomLift (𝟙 o) εo := (adj.counit.app mn).2
    rw [id_comp, ← comp_id t]
    exact inferInstance
  obtain ⟨e, ⟨he₁, he₂⟩, -⟩ := hr'.existsUnique_lift t ht c inferInstance (𝟙 d)
    (F.overIso.hom.app Y ≫ α.hom) _ inferInstance hgm
  have hel : (r' ⋙ q).IsHomLift (𝟙 d) e := by
    have : q.IsHomLift (𝟙 d) (r'.map e) := by rw [he₁]; infer_instance
    exact isHomLift_of_map _ e
  have hεc : (r' ⋙ q).IsHomLift t (εd ≫ c) := by rw [← id_comp t]; infer_instance
  obtain ⟨u, hu, hu'⟩ := F.exists_map_comp_counit hr adj t
    (x := Fiber.fiberInclusion.obj (Gd.obj n)) (εd ≫ c)
  have hgA : q.IsHomLift (𝟙 d)
      (F.overIso.inv.app (Fiber.fiberInclusion.obj (Gd.obj n)) ≫ r'.map εd ≫ α.inv) := by
    have h₁ : q.IsHomLift (𝟙 d) (F.overIso.app (Fiber.fiberInclusion.obj (Gd.obj n))).hom :=
      F.isHomLift_app _ (Gd.obj n).2
    have h₂ : q.IsHomLift (𝟙 d) (F.overIso.inv.app (Fiber.fiberInclusion.obj (Gd.obj n))) :=
      inferInstanceAs
        (q.IsHomLift (𝟙 d) (F.overIso.app (Fiber.fiberInclusion.obj (Gd.obj n))).inv)
    have h₃ : q.IsHomLift (𝟙 d) (r'.map εd) := SegalAction.isHomLift_map _ _
    infer_instance
  obtain ⟨k, ⟨hk₁, hk₂⟩, -⟩ := hr.existsUnique_lift t ht η hη (𝟙 d) _ u hgA
    (by rw [id_comp]; exact hu)
  have hkl : (r ⋙ q).IsHomLift (𝟙 d) k := by
    have : q.IsHomLift (𝟙 d) (r.map k) := by rw [hk₁]; exact hgA
    exact isHomLift_of_map _ k
  let k₀ : Gd.obj n ⟶ Y₀ := ⟨k, hkl⟩
  let e₀ : F.fibreFunctor.obj Y₀ ⟶ n := ⟨e, hel⟩
  let h₀ : Y₀ ⟶ Gd.obj n := adjd.homEquiv Y₀ n e₀
  have hh₀ : F.fibreFunctor.map h₀ ≫ adjd.counit.app n = e₀ :=
    (adjd.homEquiv_counit Y₀ n h₀).symm.trans ((adjd.homEquiv Y₀ n).symm_apply_apply e₀)
  have hke : F.toFunctor.map k ≫ e = εd := by
    obtain ⟨_, -, huniq⟩ := hr'.existsUnique_lift t ht c inferInstance (𝟙 d) (r'.map εd) (εd ≫ c)
      (SegalAction.isHomLift_map _ _) inferInstance
    refine (huniq _ ⟨?_, ?_⟩).trans (huniq εd ⟨rfl, rfl⟩).symm
    · rw [r'.map_comp, he₁, ← assoc, F.map_eq, assoc, hk₁]
      simp
    · rw [assoc, he₂, ← Functor.map_comp_assoc, hk₂, hu']
  have hkh : k₀ ≫ h₀ = 𝟙 _ := by
    refine (adjd.homEquiv _ _).symm.injective ?_
    rw [adjd.homEquiv_counit, adjd.homEquiv_counit, Functor.map_comp, assoc, hh₀]
    refine Fiber.hom_ext ?_
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, id_comp]
    exact hke
  have hhk : h₀ ≫ k₀ = 𝟙 _ := by
    let g : Y ⟶ Y := Fiber.fiberInclusion.map h₀ ≫ k
    have hgl : (r ⋙ q).IsHomLift (𝟙 d) g := (h₀ ≫ k₀).2
    have hg : F.toFunctor.map g ≫ e = e := by
      change F.toFunctor.map (Fiber.fiberInclusion.map h₀ ≫ k) ≫ e = e
      rw [Functor.map_comp, assoc, hke]
      exact congrArg Fiber.fiberInclusion.map hh₀
    refine Fiber.hom_ext ?_
    rw [Functor.map_comp, Functor.map_id]
    change g = 𝟙 Y
    have hg₁ : r.map g = 𝟙 _ := by
      have : IsIso (r'.map e) := by rw [he₁]; infer_instance
      have h₁ : r'.map (F.toFunctor.map g) = 𝟙 _ := by
        rw [← cancel_mono (r'.map e), ← r'.map_comp, hg, id_comp]
      rw [← cancel_epi (F.overIso.hom.app Y), ← F.map_eq, h₁, id_comp, comp_id]
    have hg₂ : g ≫ η = η := by
      have : (r ⋙ q).IsHomLift t (g ≫ η) := by rw [← id_comp t]; infer_instance
      refine F.eq_of_map_comp_counit hr adj t _ _ ?_
      change F.toFunctor.map (g ≫ η) ≫ εo = F.toFunctor.map η ≫ εo
      rw [Functor.map_comp, assoc, ← he₂, ← assoc, hg]
    obtain ⟨_, -, huniq⟩ := hr.existsUnique_lift t ht η hη (𝟙 d) (𝟙 (r.obj Y)) η
      (IsHomLift.id Y₀.2) (by rw [id_comp]; infer_instance)
    exact (huniq g ⟨hg₁, hg₂⟩).trans (huniq (𝟙 Y) ⟨r.map_id Y, id_comp η⟩).symm
  have : IsIso k₀ := ⟨h₀, hkh, hhk⟩
  have : IsIso k := inferInstanceAs (IsIso (Fiber.fiberInclusion.map k₀))
  refine ⟨?_, k ≫ η, ?_, ?_⟩
  · change IsIso (r'.map εd)
    rw [← hke, r'.map_comp, he₁]
    infer_instance
  · have := IsStronglyCocartesian.of_isIso (r ⋙ q) (𝟙 d) k
    rw [← id_comp t]
    infer_instance
  · change F.toFunctor.map (k ≫ η) ≫ εo = εd ≫ c
    rw [Functor.map_comp, assoc, ← he₂, reassoc_of% hke]

include hr' adj ht c in
/-- The counit of a right adjoint on the fibres over `d` lies over an isomorphism of `𝒜`. -/
theorem isIso_map_counit :
    IsIso (r'.map (Fiber.fiberInclusion.map (adjd.counit.app n))) :=
  (F.exists_transpose hr hr' adj adjd t ht n c).1

include hr' adj adjd ht c in
/-- The arrow along `t` that the counits induce is cocartesian. -/
theorem isStronglyCocartesian_of_counit
    (g : Fiber.fiberInclusion.obj (Gd.obj n) ⟶ Fiber.fiberInclusion.obj (G.obj mn))
    [(r ⋙ q).IsHomLift t g]
    (hg : F.toFunctor.map g ≫ Fiber.fiberInclusion.map (adj.counit.app mn) =
      Fiber.fiberInclusion.map (adjd.counit.app n) ≫ c) :
    (r ⋙ q).IsStronglyCocartesian t g := by
  obtain ⟨-, g₀, hg₀, hg₀'⟩ := F.exists_transpose hr hr' adj adjd t ht n c
  rwa [F.eq_of_map_comp_counit hr adj t g g₀ (hg.trans hg₀'.symm)]

include hr' adj in
/-- The arrow along `s` that the counits induce is cocartesian when the mate at the word
`(r' n, s, t)` is invertible. -/
theorem isStronglyCocartesian_of_isIso_mate (N : 𝒩) {s t : (r' ⋙ q).obj N ⟶ o} (ht : T t)
    {Gd : (r' ⋙ q).Fiber ((r' ⋙ q).obj N) ⥤ (r ⋙ q).Fiber ((r' ⋙ q).obj N)}
    (adjd : F.fibreFunctor ⊣ Gd)
    (hmate : ∀ m, IsIso (adj.homEquiv ((act hr ⟨r'.obj N, s, t, ht⟩).obj (G.obj m))
      ((act hr' ⟨r'.obj N, s, t, ht⟩).obj m)
      ((F.compIso hr hr' ⟨r'.obj N, s, t, ht⟩).hom.app (G.obj m) ≫
        (act hr' ⟨r'.obj N, s, t, ht⟩).map (adj.counit.app m))))
    {z : (r' ⋙ q).Fiber o} (c' : N ⟶ Fiber.fiberInclusion.obj z)
    [(r' ⋙ q).IsStronglyCocartesian s c']
    (g : Fiber.fiberInclusion.obj (Gd.obj (Fiber.mk rfl)) ⟶ Fiber.fiberInclusion.obj (G.obj z))
    [(r ⋙ q).IsHomLift s g]
    (hg : F.toFunctor.map g ≫ Fiber.fiberInclusion.map (adj.counit.app z) =
      Fiber.fiberInclusion.map (adjd.counit.app (Fiber.mk rfl)) ≫ c') :
    (r ⋙ q).IsStronglyCocartesian s g := by
  let n : (r' ⋙ q).Fiber ((r' ⋙ q).obj N) := Fiber.mk rfl
  let x := Fiber.fiberInclusion.obj (Gd.obj n)
  let εd : F.toFunctor.obj x ⟶ N := Fiber.fiberInclusion.map (adjd.counit.app n)
  have hεd : (r' ⋙ q).IsHomLift (𝟙 _) εd := (adjd.counit.app n).2
  obtain ⟨y', c₀, hc₀⟩ := hr'.exists_cocartesian' N rfl t
  let mn : (r' ⋙ q).Fiber o := Fiber.mk (codomain_eq (r' ⋙ q) t c₀)
  let c₁ : N ⟶ Fiber.fiberInclusion.obj mn := c₀
  have hc₁ : (r' ⋙ q).IsStronglyCocartesian t
      (a := Fiber.fiberInclusion.obj n) (b := Fiber.fiberInclusion.obj mn) c₁ := hc₀
  obtain ⟨hiso, gt, hgt, hgt'⟩ := F.exists_transpose hr hr' adj adjd t ht n (mn := mn) c₁
  have : IsIso (r'.map εd) := hiso
  obtain ⟨y, c, hc⟩ := hr.exists_cocartesian' x (Gd.obj n).2 s
  let y₀ : (r ⋙ q).Fiber o := Fiber.mk (codomain_eq (r ⋙ q) s c)
  let eu := IsStronglyCocartesian.map (r ⋙ q) s c (g := 𝟙 o) (comp_id s).symm g
  let e : y₀ ⟶ G.obj z := ⟨eu, inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 o) eu)⟩
  have hce : c ≫ eu = g := IsStronglyCocartesian.fac (r ⋙ q) s c (comp_id s).symm g
  let W : Word q o T := ⟨r'.obj N, s, t, ht⟩
  let gA : r.obj x ≅ W.obj := (F.overIso.app x).symm ≪≫ asIso (r'.map εd)
  have hgA : q.IsHomLift (𝟙 (q.obj W.obj)) gA.hom := by
    have h₁ : q.IsHomLift (𝟙 _) (F.overIso.app x).hom := F.isHomLift_app x (Gd.obj n).2
    have h₂ : q.IsHomLift (𝟙 ((r' ⋙ q).obj N)) (F.overIso.app x).inv := inferInstance
    have h₃ : q.IsHomLift (𝟙 ((r' ⋙ q).obj N)) (r'.map εd) := SegalAction.isHomLift_map _ _
    exact inferInstanceAs (q.IsHomLift (𝟙 ((r' ⋙ q).obj N))
      ((F.overIso.app x).inv ≫ r'.map εd))
  have hrefl : q.IsHomLift (𝟙 (q.obj W.obj)) (Iso.refl (r'.obj N)).hom := IsHomLift.id rfl
  have : IsIso e := by
    let c₂ : x ⟶ Fiber.fiberInclusion.obj y₀ := c
    have : (r ⋙ q).IsStronglyCocartesian W.s c₂ := hc
    have : (r' ⋙ q).IsStronglyCocartesian W.t c₁ := hc₀
    refine F.isIso_of_spans_right hr W hr' adj (hmate _) gA (Iso.refl (r'.obj N)) gt c₂ c₁ c' εd ?_
      (F.fibreFunctor.map e ≫ adj.counit.app z) hgt' ?_ e rfl
    · simp [gA, W]
    · rw [Functor.map_comp]
      let εz : F.toFunctor.obj (Fiber.fiberInclusion.obj (G.obj z)) ⟶
          Fiber.fiberInclusion.obj z := Fiber.fiberInclusion.map (adj.counit.app z)
      change F.toFunctor.map c ≫ F.toFunctor.map eu ≫ εz = εd ≫ c'
      rw [← Functor.map_comp_assoc, hce]
      exact hg
  have : IsIso eu := inferInstanceAs (IsIso (Fiber.fiberInclusion.map e))
  have := IsStronglyCocartesian.of_isIso (r ⋙ q) (𝟙 o) eu
  rw [← hce, ← comp_id s]
  infer_instance

end Right

section Left

variable {L : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o} (adj : L ⊣ F.fibreFunctor)
  {d : 𝒟} {Ld : (r' ⋙ q).Fiber d ⥤ (r ⋙ q).Fiber d}
  (adjd : Ld ⊣ F.fibreFunctor) (t : d ⟶ o) (ht : T t) (n : (r' ⋙ q).Fiber d)
  {mn : (r' ⋙ q).Fiber o} (c : Fiber.fiberInclusion.obj n ⟶ Fiber.fiberInclusion.obj mn)
  [(r' ⋙ q).IsStronglyCocartesian t c]
include hr

include hr' adj ht in
/-- The value at `n` of a left adjoint on the fibres over `d` is the pair of `r' n` and of the
value at the pushforward: its unit lies over an isomorphism, there is a cocartesian arrow
compatible with the units. -/
theorem exists_cotranspose : IsIso (r'.map (Fiber.fiberInclusion.map (adjd.unit.app n))) ∧
    (∃ g : Fiber.fiberInclusion.obj (Ld.obj n) ⟶ Fiber.fiberInclusion.obj (L.obj mn),
      (r ⋙ q).IsStronglyCocartesian t g ∧
      Fiber.fiberInclusion.map (adjd.unit.app n) ≫ F.toFunctor.map g =
        c ≫ Fiber.fiberInclusion.map (adj.unit.app mn)) := by
  let x := Fiber.fiberInclusion.obj (Ld.obj n)
  let ηd : Fiber.fiberInclusion.obj n ⟶ F.toFunctor.obj x :=
    Fiber.fiberInclusion.map (adjd.unit.app n)
  let ηo : Fiber.fiberInclusion.obj mn ⟶ F.toFunctor.obj (Fiber.fiberInclusion.obj (L.obj mn)) :=
    Fiber.fiberInclusion.map (adj.unit.app mn)
  have hηd : (r' ⋙ q).IsHomLift (𝟙 d) ηd := (adjd.unit.app n).2
  have hηo : (r' ⋙ q).IsHomLift (𝟙 o) ηo := (adj.unit.app mn).2
  obtain ⟨Y, η, α, hη, hα⟩ := hr.exists_pair t ht (r'.obj (Fiber.fiberInclusion.obj n)) n.2
    (L.obj mn)
  let Y₀ : (r ⋙ q).Fiber d := Fiber.mk (domain_eq (r ⋙ q) t η)
  have hY : q.IsHomLift (𝟙 d) (F.overIso.app Y).hom := F.isHomLift_app Y Y₀.2
  have hFη := F.map_cocartesian t η hη
  have hgA : q.IsHomLift (𝟙 d) (α.inv ≫ (F.overIso.app Y).inv) := inferInstance
  obtain ⟨e, ⟨he₁, he₂⟩, -⟩ := hr'.existsUnique_lift t ht (F.toFunctor.map η) hFη (𝟙 d)
    (α.inv ≫ (F.overIso.app Y).inv) (c ≫ ηo) hgA (by rw [id_comp, ← comp_id t]; infer_instance)
  have hel : (r' ⋙ q).IsHomLift (𝟙 d) e := by
    have : q.IsHomLift (𝟙 d) (r'.map e) := by rw [he₁]; infer_instance
    exact isHomLift_of_map _ e
  have hiso : IsIso (r'.map e) := by rw [he₁]; infer_instance
  have hadj : ∀ {R : 𝒟} (f : R ⟶ o) {w : 𝒩} (π : w ⟶ Fiber.fiberInclusion.obj mn)
      [(r' ⋙ q).IsStronglyCocartesian f π] (a : L.obj mn ⟶ L.obj mn),
      π ≫ ηo ≫ F.toFunctor.map (Fiber.fiberInclusion.map a) = π ≫ ηo → a = 𝟙 _ := by
    intro R f w π _ a h
    refine (adj.homEquiv _ _).injective ?_
    rw [adj.homEquiv_unit, adj.homEquiv_unit, CategoryTheory.Functor.map_id]
    refine Eq.trans ?_ (comp_id _).symm
    exact Fiber.hom_ext (@IsStronglyCocartesian.ext _ _ _ _ (r' ⋙ q) _ _ _ _ f π _ _ _ (𝟙 o) _ _
      (adj.unit.app mn ≫ F.fibreFunctor.map a).2 (adj.unit.app mn).2 h)
  obtain ⟨y, φ, hφ⟩ := hr.exists_cocartesian' x (Ld.obj n).2 t
  let y₀ : (r ⋙ q).Fiber o := Fiber.mk (codomain_eq (r ⋙ q) t φ)
  have hFφ := F.map_cocartesian t φ hφ
  have hw : (r' ⋙ q).IsHomLift t (ηd ≫ F.toFunctor.map φ) := by
    rw [← id_comp t]; infer_instance
  let vu := IsStronglyCocartesian.map (r' ⋙ q) t c (g := 𝟙 o) (comp_id t).symm
    (ηd ≫ F.toFunctor.map φ)
  let v : mn ⟶ F.fibreFunctor.obj y₀ := ⟨vu, inferInstanceAs ((r' ⋙ q).IsHomLift (𝟙 o) vu)⟩
  let b : L.obj mn ⟶ y₀ := (adj.homEquiv mn y₀).symm v
  let bu : Fiber.fiberInclusion.obj (L.obj mn) ⟶ y := Fiber.fiberInclusion.map b
  have hbu : (r ⋙ q).IsHomLift (𝟙 o) bu := b.2
  have hb : adj.unit.app mn ≫ F.fibreFunctor.map b = v :=
    (adj.homEquiv_unit mn y₀ b).symm.trans ((adj.homEquiv mn y₀).apply_symm_apply v)
  have hb' : ηo ≫ F.toFunctor.map bu = vu := congrArg Fiber.fiberInclusion.map hb
  have hvu : c ≫ vu = ηd ≫ F.toFunctor.map φ :=
    IsStronglyCocartesian.fac (r' ⋙ q) t c (comp_id t).symm (ηd ≫ F.toFunctor.map φ)
  have hkA : q.IsHomLift (𝟙 d) (α.hom ≫ r'.map ηd ≫ F.overIso.hom.app x) := by
    have h₁ : q.IsHomLift (𝟙 d) (F.overIso.hom.app x) := F.isHomLift_app x (Ld.obj n).2
    have h₂ : q.IsHomLift (𝟙 d) (r'.map ηd) := SegalAction.isHomLift_map _ _
    infer_instance
  obtain ⟨k, ⟨hk₁, hk₂⟩, -⟩ := hr.existsUnique_lift t ht φ hφ (𝟙 d) _ (η ≫ bu) hkA
    (by rw [id_comp, ← comp_id t]; infer_instance)
  have hkl : (r ⋙ q).IsHomLift (𝟙 d) k := by
    have : q.IsHomLift (𝟙 d) (r.map k) := by rw [hk₁]; exact hkA
    exact isHomLift_of_map _ k
  let k₀ : Y₀ ⟶ Ld.obj n := ⟨k, hkl⟩
  let e₀ : n ⟶ F.fibreFunctor.obj Y₀ := ⟨e, hel⟩
  let h₀ : Ld.obj n ⟶ Y₀ := (adjd.homEquiv n Y₀).symm e₀
  let hu : x ⟶ Y := Fiber.fiberInclusion.map h₀
  have hh₀ : adjd.unit.app n ≫ F.fibreFunctor.map h₀ = e₀ :=
    (adjd.homEquiv_unit n Y₀ h₀).symm.trans ((adjd.homEquiv n Y₀).apply_symm_apply e₀)
  have hh : ηd ≫ F.toFunctor.map hu = e := congrArg Fiber.fiberInclusion.map hh₀
  have hek : e ≫ F.toFunctor.map k = ηd := by
    obtain ⟨_, -, huniq⟩ := hr'.existsUnique_lift t ht (F.toFunctor.map φ) hFφ (𝟙 d) (r'.map ηd)
      (ηd ≫ F.toFunctor.map φ) (SegalAction.isHomLift_map _ _) (by rw [id_comp]; exact hw)
    refine (huniq _ ⟨?_, ?_⟩).trans (huniq ηd ⟨rfl, rfl⟩).symm
    · rw [r'.map_comp, he₁, ← cancel_mono (F.overIso.hom.app x), assoc, assoc, F.map_eq, hk₁]
      simp
    · rw [assoc, ← F.toFunctor.map_comp, hk₂, F.toFunctor.map_comp, reassoc_of% he₂, hb', hvu]
  have hhk : h₀ ≫ k₀ = 𝟙 _ := by
    refine (adjd.homEquiv _ _).injective ?_
    rw [adjd.homEquiv_unit, adjd.homEquiv_unit, Functor.map_comp, reassoc_of% hh₀,
      CategoryTheory.Functor.map_id]
    refine Eq.trans ?_ (comp_id _).symm
    exact Fiber.hom_ext hek
  have key : ∀ g : Y ⟶ Fiber.fiberInclusion.obj (L.obj mn), (r ⋙ q).IsHomLift t g →
      e ≫ F.toFunctor.map g = c ≫ ηo → g = η := fun g hgl hg => by
    let au := IsStronglyCocartesian.map (r ⋙ q) t η (g := 𝟙 o) (comp_id t).symm g
    let a : L.obj mn ⟶ L.obj mn := ⟨au, inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 o) au)⟩
    have ha : η ≫ au = g := IsStronglyCocartesian.fac (r ⋙ q) t η (comp_id t).symm g
    have ha' : a = 𝟙 _ := hadj t c a (by
      change c ≫ ηo ≫ F.toFunctor.map au = c ≫ ηo
      rw [← assoc, ← he₂, assoc, ← F.toFunctor.map_comp, ha, hg, he₂])
    rw [← ha, show au = 𝟙 _ from congrArg Subtype.val ha']
    exact comp_id η
  have hkh : k₀ ≫ h₀ = 𝟙 _ := by
    let g : Y ⟶ Y := k ≫ hu
    have hgl : (r ⋙ q).IsHomLift (𝟙 d) g := (k₀ ≫ h₀).2
    have hg : e ≫ F.toFunctor.map g = e := by
      change e ≫ F.toFunctor.map (k ≫ hu) = e
      rw [Functor.map_comp, reassoc_of% hek, hh]
    refine Fiber.hom_ext ?_
    rw [Functor.map_comp, Functor.map_id]
    change g = 𝟙 Y
    have hg₁ : r.map g = 𝟙 _ := by
      have h₁ : r'.map (F.toFunctor.map g) = 𝟙 _ := by
        rw [← cancel_epi (r'.map e), ← r'.map_comp, hg, comp_id]
      rw [← cancel_epi (F.overIso.hom.app Y), ← F.map_eq, h₁, id_comp, comp_id]
    have hg₂ : g ≫ η = η := key _ (by rw [← id_comp t]; infer_instance)
      (by rw [Functor.map_comp, reassoc_of% hg, he₂])
    obtain ⟨_, -, huniq⟩ := hr.existsUnique_lift t ht η hη (𝟙 d) (𝟙 (r.obj Y)) η
      (IsHomLift.id Y₀.2) (by rw [id_comp]; infer_instance)
    exact (huniq g ⟨hg₁, hg₂⟩).trans (huniq (𝟙 Y) ⟨r.map_id Y, id_comp η⟩).symm
  have : IsIso h₀ := ⟨k₀, hhk, hkh⟩
  have : IsIso k₀ := ⟨h₀, hkh, hhk⟩
  have : IsIso hu := inferInstanceAs (IsIso (Fiber.fiberInclusion.map h₀))
  have : IsIso k := inferInstanceAs (IsIso (Fiber.fiberInclusion.map k₀))
  have hul : (r ⋙ q).IsHomLift (𝟙 d) hu := h₀.2
  have hhη : (r ⋙ q).IsStronglyCocartesian t (hu ≫ η) := by
    have := IsStronglyCocartesian.of_isIso (r ⋙ q) (𝟙 d) hu
    rw [← id_comp t]
    infer_instance
  refine ⟨?_, hu ≫ η, hhη, ?_⟩
  · change IsIso (r'.map ηd)
    rw [← hek, r'.map_comp]
    infer_instance
  · change ηd ≫ F.toFunctor.map (hu ≫ η) = c ≫ ηo
    rw [Functor.map_comp, reassoc_of% hh, he₂]

include hr' adj ht c in
/-- The unit of a left adjoint on the fibres over `d` lies over an isomorphism of `𝒜`. -/
theorem isIso_map_unit :
    IsIso (r'.map (Fiber.fiberInclusion.map (adjd.unit.app n))) :=
  (F.exists_cotranspose hr hr' adj adjd t ht n c).1

include hr' adj in
/-- The units induce a cocartesian arrow along `s` when the mate at the word `(r' n, s, t)` is
invertible. -/
theorem exists_isStronglyCocartesian_of_isIso_leftMate (N : 𝒩) {s t : (r' ⋙ q).obj N ⟶ o}
    (ht : T t)
    {Ld : (r' ⋙ q).Fiber ((r' ⋙ q).obj N) ⥤ (r ⋙ q).Fiber ((r' ⋙ q).obj N)}
    (adjd : Ld ⊣ F.fibreFunctor)
    (hmate : ∀ m, IsIso ((adj.homEquiv ((act hr' ⟨r'.obj N, s, t, ht⟩).obj m)
      ((act hr ⟨r'.obj N, s, t, ht⟩).obj (L.obj m))).symm
      ((act hr' ⟨r'.obj N, s, t, ht⟩).map (adj.unit.app m) ≫
        (F.compIso hr hr' ⟨r'.obj N, s, t, ht⟩).inv.app (L.obj m))))
    {z : (r' ⋙ q).Fiber o} (c' : N ⟶ Fiber.fiberInclusion.obj z)
    [(r' ⋙ q).IsStronglyCocartesian s c'] :
    ∃ g : Fiber.fiberInclusion.obj (Ld.obj (Fiber.mk rfl)) ⟶ Fiber.fiberInclusion.obj (L.obj z),
      (r ⋙ q).IsStronglyCocartesian s g ∧
        Fiber.fiberInclusion.map (adjd.unit.app (Fiber.mk rfl)) ≫ F.toFunctor.map g =
          c' ≫ Fiber.fiberInclusion.map (adj.unit.app z) := by
  let n : (r' ⋙ q).Fiber ((r' ⋙ q).obj N) := Fiber.mk rfl
  let x := Fiber.fiberInclusion.obj (Ld.obj n)
  let ηd : N ⟶ F.toFunctor.obj x := Fiber.fiberInclusion.map (adjd.unit.app n)
  have hηd : (r' ⋙ q).IsHomLift (𝟙 _) ηd := (adjd.unit.app n).2
  let ηz : Fiber.fiberInclusion.obj z ⟶ F.toFunctor.obj (Fiber.fiberInclusion.obj (L.obj z)) :=
    Fiber.fiberInclusion.map (adj.unit.app z)
  obtain ⟨y', c₀, hc₀⟩ := hr'.exists_cocartesian' N rfl t
  let mn : (r' ⋙ q).Fiber o := Fiber.mk (codomain_eq (r' ⋙ q) t c₀)
  let c₁ : N ⟶ Fiber.fiberInclusion.obj mn := c₀
  have hc₁ : (r' ⋙ q).IsStronglyCocartesian t
      (a := Fiber.fiberInclusion.obj n) (b := Fiber.fiberInclusion.obj mn) c₁ := hc₀
  obtain ⟨hiso, gt, hgt, hgt'⟩ :=
    F.exists_cotranspose hr hr' adj adjd t ht n (mn := mn) c₁
  have : IsIso (r'.map ηd) := hiso
  obtain ⟨y, c, hc⟩ := hr.exists_cocartesian' x (Ld.obj n).2 s
  let y₀ : (r ⋙ q).Fiber o := Fiber.mk (codomain_eq (r ⋙ q) s c)
  let c₂ : x ⟶ Fiber.fiberInclusion.obj y₀ := c
  have hFc := F.map_cocartesian s c hc
  have hw : (r' ⋙ q).IsHomLift s (ηd ≫ F.toFunctor.map c) := by
    rw [← id_comp s]; infer_instance
  let θu := IsStronglyCocartesian.map (r' ⋙ q) s c' (g := 𝟙 o) (comp_id s).symm
    (ηd ≫ F.toFunctor.map c)
  let θ : z ⟶ F.fibreFunctor.obj y₀ := ⟨θu, inferInstanceAs ((r' ⋙ q).IsHomLift (𝟙 o) θu)⟩
  have hθ : c' ≫ θu = ηd ≫ F.toFunctor.map c :=
    IsStronglyCocartesian.fac (r' ⋙ q) s c' (comp_id s).symm (ηd ≫ F.toFunctor.map c)
  let e : L.obj z ⟶ y₀ := (adj.homEquiv z y₀).symm θ
  have he : adj.unit.app z ≫ F.fibreFunctor.map e = θ :=
    (adj.homEquiv_unit z y₀ e).symm.trans ((adj.homEquiv z y₀).apply_symm_apply θ)
  let W : Word q o T := ⟨r'.obj N, s, t, ht⟩
  have : (r ⋙ q).IsStronglyCocartesian W.s c₂ := hc
  have : (r' ⋙ q).IsStronglyCocartesian W.t c₁ := hc₀
  have h₁ : q.IsHomLift (𝟙 ((r' ⋙ q).obj N)) (F.overIso.hom.app x) :=
    F.isHomLift_app x (Ld.obj n).2
  have h₂ : q.IsHomLift (𝟙 ((r' ⋙ q).obj N)) (r'.map ηd) := SegalAction.isHomLift_map _ _
  let i : r'.obj N ≅ r.obj x := asIso (r'.map ηd ≫ F.overIso.hom.app x)
  have h₃ : q.IsHomLift (𝟙 ((r' ⋙ q).obj N)) i.hom :=
    inferInstanceAs (q.IsHomLift (𝟙 ((r' ⋙ q).obj N)) (r'.map ηd ≫ F.overIso.hom.app x))
  let gA : r.obj x ≅ W.obj := i.symm
  have hgA : q.IsHomLift (𝟙 (q.obj W.obj)) gA.hom :=
    inferInstanceAs (q.IsHomLift (𝟙 ((r' ⋙ q).obj N)) i.inv)
  have hrefl : q.IsHomLift (𝟙 (q.obj W.obj)) (Iso.refl (r'.obj N)).hom := IsHomLift.id rfl
  have : IsIso e := by
    refine F.isIso_of_spans_left hr W hr' adj (hmate _) gA (Iso.refl (r'.obj N)) gt c₂ c₁ c' ηd ?_
      θ hgt'.symm hθ e he
    change r'.map ηd ≫ F.overIso.hom.app x ≫ i.inv = 𝟙 _
    rw [← assoc]
    exact i.hom_inv_id
  let eu : Fiber.fiberInclusion.obj (L.obj z) ⟶ y := Fiber.fiberInclusion.map e
  let eu' : y ⟶ Fiber.fiberInclusion.obj (L.obj z) := Fiber.fiberInclusion.map (inv e)
  have hee : eu ≫ eu' = 𝟙 _ := congrArg Subtype.val (IsIso.hom_inv_id e)
  have hee' : eu' ≫ eu = 𝟙 _ := congrArg Subtype.val (IsIso.inv_hom_id e)
  have : IsIso eu' := ⟨eu, hee', hee⟩
  have : (r ⋙ q).IsHomLift (𝟙 o) eu' := (inv e).2
  have := IsStronglyCocartesian.of_isIso (r ⋙ q) (𝟙 o) eu'
  have h : (r ⋙ q).IsStronglyCocartesian (s ≫ 𝟙 o) (c ≫ eu') := inferInstance
  rw [comp_id] at h
  refine ⟨c ≫ eu', h, ?_⟩
  have he' : ηz ≫ F.toFunctor.map eu = θu := congrArg Subtype.val he
  change ηd ≫ F.toFunctor.map (c ≫ eu') = c' ≫ ηz
  rw [F.toFunctor.map_comp, ← assoc, ← hθ, ← he', assoc, assoc, ← F.toFunctor.map_comp, hee,
    CategoryTheory.Functor.map_id, comp_id]

end Left

end CategoryTheory.SegalAction.LinearHom
