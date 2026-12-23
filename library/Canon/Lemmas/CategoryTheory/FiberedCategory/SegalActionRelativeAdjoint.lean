import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionAdjoint

/-!
# Relative adjoints preserve cocartesian arrows

Let `F : 𝒳 ⥤ 𝒩` be a functor over `𝒜` that preserves cocartesian arrows, between categories with
Segal's condition along certain arrows `t : d ⟶ o`.  A functor `𝒩 ⥤ 𝒳` over `𝒜` whose values are,
by a natural counit, those of right adjoints on the fibres preserves cocartesian arrows as soon as
the mates at enough words are invertible (Lurie, *Higher algebra*, Example 7.3.2.8).  Dually for
left adjoints.

## Main results

* `CategoryTheory.SegalAction.IsTensored.isStronglyCocartesian_of_comp`: cocartesian arrows are
  recognised on the two entries.
* `CategoryTheory.SegalAction.LinearHom.isStronglyCocartesian_map_of_counits`: right adjoints,
  with `isStronglyCocartesian_map_of_counit_last` for the arrows of Segal's condition.
* `CategoryTheory.SegalAction.LinearHom.exists_isStronglyCocartesian_of_units`,
  `CategoryTheory.SegalAction.LinearHom.isStronglyCocartesian_map_of_units`: left adjoints.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.SegalAction

open CategoryTheory.Functor Category IsHomLift

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- An arrow is cocartesian if its image in `𝒜` is and if its composite with a cocartesian arrow
along which Segal's condition holds is. -/
theorem IsTensored.isStronglyCocartesian_of_comp (hr : IsTensored q r o T) {x x' m : 𝒳}
    {R d : 𝒟} (f : R ⟶ d) (t : d ⟶ o) (ht : T t) (g : x ⟶ x') [(r ⋙ q).IsHomLift f g]
    (φ : x' ⟶ m) [(r ⋙ q).IsStronglyCocartesian t φ] (hA : q.IsStronglyCocartesian f (r.map g))
    (hm : (r ⋙ q).IsStronglyCocartesian (f ≫ t) (g ≫ φ)) :
    (r ⋙ q).IsStronglyCocartesian f g := by
  obtain rfl := codomain_eq (r ⋙ q) f g
  let W : Word q o T := ⟨r.obj x', t, t, ht⟩
  let m₀ : (r ⋙ q).Fiber o := Fiber.mk (codomain_eq (r ⋙ q) t φ)
  let φ₀ : x' ⟶ Fiber.fiberInclusion.obj m₀ := φ
  have : (r ⋙ q).IsStronglyCocartesian W.t φ₀ := ‹_›
  have hid : q.IsHomLift (𝟙 (q.obj W.obj)) (𝟙 (r.obj x')) := IsHomLift.id rfl
  have : (r ⋙ q).IsHomLift (𝟙 (q.obj W.obj) ≫ W.t) φ₀ := by rw [id_comp]; infer_instance
  let ι := hr.toPair W m₀ (𝟙 (q.obj W.obj)) (𝟙 (r.obj x')) φ₀
  have hι : r.map ι ≫ (hr.wordIso W m₀).hom = 𝟙 _ :=
    hr.map_toPair W m₀ (𝟙 (q.obj W.obj)) (𝟙 (r.obj x')) φ₀
  have hιA : IsIso (r.map ι) := by
    rw [(Iso.eq_comp_inv _).2 hι]
    infer_instance
  have : q.IsHomLift (𝟙 (q.obj W.obj)) (r.map ι) := SegalAction.isHomLift_map _ _
  have hιm : ι ≫ hr.proj W m₀ = φ₀ := hr.toPair_proj W m₀ _ _ _
  have := hr.isStronglyCocartesian_toPair W m₀ (𝟙 (q.obj W.obj)) ι
    (IsStronglyCocartesian.of_isIso q _ _) (by rw [hιm, id_comp]; infer_instance)
  have := IsStronglyCocartesian.isIso_of_base_isIso (r ⋙ q) (𝟙 (q.obj W.obj)) ι
  have hg : (r ⋙ q).IsHomLift (f ≫ 𝟙 (q.obj W.obj)) (g ≫ ι) := inferInstance
  have hgι : (r ⋙ q).IsStronglyCocartesian f (g ≫ ι) := by
    have hg' : (r ⋙ q).IsHomLift (f : R ⟶ q.obj W.obj) (g ≫ ι) := by
      erw [comp_id] at hg
      exact hg
    refine @IsTensored.isStronglyCocartesian_toPair _ _ _ _ _ _ q r o T hr W m₀ x R f (g ≫ ι) hg'
      ?_ (by rwa [assoc, hιm])
    have := IsStronglyCocartesian.of_isIso q (𝟙 (q.obj W.obj)) (r.map ι)
    have h := @IsStronglyCocartesian.comp _ _ _ _ q _ _ _ _ _ _ (f : R ⟶ q.obj W.obj)
      (𝟙 (q.obj W.obj)) (r.map g) (r.map ι) hA this
    rw [r.map_comp]
    erw [comp_id] at h
    exact h
  have hinv : (r ⋙ q).IsHomLift (𝟙 (q.obj W.obj)) (asIso ι).inv := by
    have : (r ⋙ q).IsHomLift (𝟙 (q.obj W.obj)) (asIso ι).hom :=
      inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 (q.obj W.obj)) ι)
    infer_instance
  have := IsStronglyCocartesian.of_isIso (r ⋙ q) (𝟙 (q.obj W.obj)) (asIso ι).inv
  have h : (r ⋙ q).IsStronglyCocartesian (f ≫ 𝟙 (q.obj W.obj))
      ((g ≫ ι) ≫ (asIso ι).inv) := inferInstance
  rw [assoc, asIso_inv, IsIso.hom_inv_id, comp_id] at h
  erw [comp_id] at h
  exact h

/-- A functor over `𝒜` preserves cocartesian arrows if it preserves those along arrows of `T`
and if every arrow to `o` factors through one along which it preserves them, by an arrow whose
composite with one of `T` is in `T`. -/
theorem isStronglyCocartesian_map_of_vertices (hr : IsTensored q r o T)
    (hr' : IsTensored q r' o T) (K : 𝒩 ⥤ 𝒳)
    (hlift : ∀ {R S : 𝒟} (f : R ⟶ S) {N N' : 𝒩} (φ : N ⟶ N'),
      (r' ⋙ q).IsHomLift f φ → (r ⋙ q).IsHomLift f (K.map φ))
    (hA : ∀ {R S : 𝒟} (f : R ⟶ S) {N N' : 𝒩} (φ : N ⟶ N'),
      (r' ⋙ q).IsStronglyCocartesian f φ → q.IsStronglyCocartesian f (r.map (K.map φ)))
    (hT : ∀ d : 𝒟, ∃ t : d ⟶ o, T t)
    (hlast : ∀ {d : 𝒟} (t : d ⟶ o), T t → ∀ {N z : 𝒩} (c : N ⟶ z),
      (r' ⋙ q).IsStronglyCocartesian t c → (r ⋙ q).IsStronglyCocartesian t (K.map c))
    (hfac : ∀ {d : 𝒟} (s : d ⟶ o), ∃ (d₁ : 𝒟) (ψ : d ⟶ d₁) (s₁ t₁ : d₁ ⟶ o),
      T t₁ ∧ T (ψ ≫ t₁) ∧ ψ ≫ s₁ = s ∧ ∀ {N z : 𝒩} (c : N ⟶ z),
        (r' ⋙ q).IsStronglyCocartesian s₁ c → (r ⋙ q).IsStronglyCocartesian s₁ (K.map c))
    {R S : 𝒟} (f : R ⟶ S) {N N' : 𝒩} (φ : N ⟶ N') (hφ : (r' ⋙ q).IsStronglyCocartesian f φ) :
    (r ⋙ q).IsStronglyCocartesian f (K.map φ) := by
  have crit : ∀ {R S : 𝒟} (f : R ⟶ S) (t : S ⟶ o), T t → ∀ {N N' z : 𝒩} (φ : N ⟶ N')
      (c : N' ⟶ z), (r' ⋙ q).IsStronglyCocartesian f φ → (r' ⋙ q).IsStronglyCocartesian t c →
      (∀ {N z : 𝒩} (c : N ⟶ z), (r' ⋙ q).IsStronglyCocartesian (f ≫ t) c →
        (r ⋙ q).IsStronglyCocartesian (f ≫ t) (K.map c)) →
      (r ⋙ q).IsStronglyCocartesian f (K.map φ) := by
    intro R S f t ht N N' z φ c hφ hc h
    have := hlift f φ hφ.toIsHomLift
    have := hlast t ht c hc
    refine hr.isStronglyCocartesian_of_comp f t ht (K.map φ) (K.map c) (hA f φ hφ) ?_
    rw [← K.map_comp]
    exact h (φ ≫ c) inferInstance
  obtain ⟨t, ht⟩ := hT S
  obtain ⟨z, c, hc⟩ := hr'.exists_cocartesian' N' (codomain_eq (r' ⋙ q) f φ) t
  refine crit f t ht φ c hφ hc fun {M w} c' hc' => ?_
  obtain ⟨d₁, ψ, s₁, t₁, ht₁, hψt, hs, hmain⟩ := hfac (f ≫ t)
  obtain ⟨M₁, c₁, hc₁⟩ := hr'.exists_cocartesian' M (domain_eq (r' ⋙ q) (f ≫ t) c') ψ
  obtain ⟨w₁, e₁, he₁⟩ := hr'.exists_cocartesian' M₁ (codomain_eq (r' ⋙ q) ψ c₁) t₁
  have h₁ : (r ⋙ q).IsStronglyCocartesian ψ (K.map c₁) :=
    crit ψ t₁ ht₁ c₁ e₁ hc₁ he₁ fun c hc => hlast _ hψt c hc
  let c₂ := IsStronglyCocartesian.map (r' ⋙ q) ψ c₁ (g := s₁) hs.symm c'
  have hcc : c₁ ≫ c₂ = c' := IsStronglyCocartesian.fac (r' ⋙ q) ψ c₁ hs.symm c'
  have : (r' ⋙ q).IsStronglyCocartesian (ψ ≫ s₁) (c₁ ≫ c₂) := by rw [hcc, hs]; exact hc'
  have : (r' ⋙ q).IsStronglyCocartesian s₁ c₂ :=
    IsStronglyCocartesian.of_comp (p := r' ⋙ q) (f := ψ) (φ := c₁)
  have := hmain c₂ this
  rw [← hs, ← hcc, K.map_comp]
  infer_instance

namespace LinearHom

variable (hr : IsTensored q r o T) (hr' : IsTensored q r' o T) (F : LinearHom q r r')
  (K : 𝒩 ⥤ 𝒳)
  (hlift : ∀ {R S : 𝒟} (f : R ⟶ S) {N N' : 𝒩} (φ : N ⟶ N'),
    (r' ⋙ q).IsHomLift f φ → (r ⋙ q).IsHomLift f (K.map φ))
  (hA : ∀ {R S : 𝒟} (f : R ⟶ S) {N N' : 𝒩} (φ : N ⟶ N'),
    (r' ⋙ q).IsStronglyCocartesian f φ → q.IsStronglyCocartesian f (r.map (K.map φ)))
  (hT : ∀ d : 𝒟, ∃ t : d ⟶ o, T t)

include hlift in
/-- The image of an arrow to `o` under a functor with a counit is cocartesian as soon as its
transpose on the fibres is. -/
theorem isStronglyCocartesian_map_of_transpose (e : ∀ N : 𝒩, F.toFunctor.obj (K.obj N) ⟶ N)
    (hnat : ∀ {N N' : 𝒩} (φ : N ⟶ N'), F.toFunctor.map (K.map φ) ≫ e N' = e N ≫ φ)
    {G : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o} (adj : F.fibreFunctor ⊣ G)
    (hU₀ : ∀ m : (r' ⋙ q).Fiber o,
      ∃ u : K.obj (Fiber.fiberInclusion.obj m) ≅ Fiber.fiberInclusion.obj (G.obj m),
        (r ⋙ q).IsHomLift (𝟙 o) u.hom ∧
          F.toFunctor.map u.hom ≫ Fiber.fiberInclusion.map (adj.counit.app m) =
            e (Fiber.fiberInclusion.obj m))
    (hU : ∀ N : 𝒩, ∃ (Gd : (r' ⋙ q).Fiber ((r' ⋙ q).obj N) ⥤ (r ⋙ q).Fiber ((r' ⋙ q).obj N))
      (adjd : F.fibreFunctor ⊣ Gd)
      (u : K.obj N ≅ Fiber.fiberInclusion.obj (Gd.obj (Fiber.mk rfl))),
        (r ⋙ q).IsHomLift (𝟙 ((r' ⋙ q).obj N)) u.hom ∧
          F.toFunctor.map u.hom ≫
            Fiber.fiberInclusion.map (adjd.counit.app (Fiber.mk rfl)) = e N)
    {N : 𝒩} (s : (r' ⋙ q).obj N ⟶ o) (z : (r' ⋙ q).Fiber o)
    (c : N ⟶ Fiber.fiberInclusion.obj z) (hc : (r' ⋙ q).IsStronglyCocartesian s c)
    (h : ∀ (Gd : (r' ⋙ q).Fiber ((r' ⋙ q).obj N) ⥤ (r ⋙ q).Fiber ((r' ⋙ q).obj N))
      (adjd : F.fibreFunctor ⊣ Gd)
      (g : Fiber.fiberInclusion.obj (Gd.obj (Fiber.mk rfl)) ⟶
        Fiber.fiberInclusion.obj (G.obj z)), (r ⋙ q).IsHomLift s g →
      F.toFunctor.map g ≫ Fiber.fiberInclusion.map (adj.counit.app z) =
        Fiber.fiberInclusion.map (adjd.counit.app (Fiber.mk rfl)) ≫ c →
      (r ⋙ q).IsStronglyCocartesian s g) :
    (r ⋙ q).IsStronglyCocartesian s (K.map c) := by
  obtain ⟨Gd, adjd, u, hu, hue⟩ := hU N
  obtain ⟨v, hv, hve⟩ := hU₀ z
  have hKc := hlift s c hc.toIsHomLift
  have huinv : (r ⋙ q).IsHomLift (𝟙 ((r' ⋙ q).obj N)) u.inv := inferInstance
  have hvinv : (r ⋙ q).IsHomLift (𝟙 o) v.inv := inferInstance
  let g := u.inv ≫ K.map c ≫ v.hom
  have hg : (r ⋙ q).IsHomLift s g := by
    have : (r ⋙ q).IsHomLift (𝟙 _ ≫ s ≫ 𝟙 o) g := inferInstance
    rwa [id_comp, comp_id] at this
  let εN : F.toFunctor.obj (Fiber.fiberInclusion.obj (Gd.obj (Fiber.mk rfl))) ⟶ N :=
    Fiber.fiberInclusion.map (adjd.counit.app (Fiber.mk rfl))
  let εz : F.toFunctor.obj (Fiber.fiberInclusion.obj (G.obj z)) ⟶ Fiber.fiberInclusion.obj z :=
    Fiber.fiberInclusion.map (adj.counit.app z)
  have hue' : F.toFunctor.map u.hom ≫ εN = e N := hue
  have hve' : F.toFunctor.map v.hom ≫ εz = e _ := hve
  have := h Gd adjd g hg (by
    change F.toFunctor.map g ≫ εz = εN ≫ c
    simp only [g, Functor.map_comp, assoc]
    rw [hve', hnat, ← assoc, ← hue', ← F.toFunctor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, id_comp])
  have := IsStronglyCocartesian.of_isIso (r ⋙ q) (𝟙 ((r' ⋙ q).obj N)) u.hom
  have := IsStronglyCocartesian.of_isIso (r ⋙ q) (𝟙 o) v.inv
  have hcomp : (r ⋙ q).IsStronglyCocartesian (𝟙 _ ≫ s ≫ 𝟙 o) (u.hom ≫ g ≫ v.inv) :=
    inferInstance
  rw [id_comp, comp_id] at hcomp
  simpa [g] using hcomp

include hr hr' hlift in
/-- A functor with a counit that is, at each object, that of a right adjoint on the fibre
preserves cocartesian arrows along the arrows of Segal's condition. -/
theorem isStronglyCocartesian_map_of_counit_last (e : ∀ N : 𝒩, F.toFunctor.obj (K.obj N) ⟶ N)
    (hnat : ∀ {N N' : 𝒩} (φ : N ⟶ N'), F.toFunctor.map (K.map φ) ≫ e N' = e N ≫ φ)
    {G : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o} (adj : F.fibreFunctor ⊣ G)
    (hU₀ : ∀ m : (r' ⋙ q).Fiber o,
      ∃ u : K.obj (Fiber.fiberInclusion.obj m) ≅ Fiber.fiberInclusion.obj (G.obj m),
        (r ⋙ q).IsHomLift (𝟙 o) u.hom ∧
          F.toFunctor.map u.hom ≫ Fiber.fiberInclusion.map (adj.counit.app m) =
            e (Fiber.fiberInclusion.obj m))
    (hU : ∀ N : 𝒩, ∃ (Gd : (r' ⋙ q).Fiber ((r' ⋙ q).obj N) ⥤ (r ⋙ q).Fiber ((r' ⋙ q).obj N))
      (adjd : F.fibreFunctor ⊣ Gd)
      (u : K.obj N ≅ Fiber.fiberInclusion.obj (Gd.obj (Fiber.mk rfl))),
        (r ⋙ q).IsHomLift (𝟙 ((r' ⋙ q).obj N)) u.hom ∧
          F.toFunctor.map u.hom ≫
            Fiber.fiberInclusion.map (adjd.counit.app (Fiber.mk rfl)) = e N)
    {d : 𝒟} (t : d ⟶ o) (ht : T t) {N z : 𝒩} (c : N ⟶ z)
    (hc : (r' ⋙ q).IsStronglyCocartesian t c) :
    (r ⋙ q).IsStronglyCocartesian t (K.map c) := by
  obtain rfl := domain_eq (r' ⋙ q) t c
  refine F.isStronglyCocartesian_map_of_transpose K hlift e hnat adj hU₀ hU t
    (Fiber.mk (codomain_eq (r' ⋙ q) t c)) c hc fun Gd adjd g hg hgc => ?_
  have : (r' ⋙ q).IsStronglyCocartesian t
      (a := Fiber.fiberInclusion.obj (Fiber.mk (p := r' ⋙ q) (a := N) rfl))
      (b := Fiber.fiberInclusion.obj (Fiber.mk (codomain_eq (r' ⋙ q) t c))) c := hc
  let c₁ : Fiber.fiberInclusion.obj (Fiber.mk (p := r' ⋙ q) (a := N) rfl) ⟶
      Fiber.fiberInclusion.obj (Fiber.mk (codomain_eq (r' ⋙ q) t c)) := c
  exact F.isStronglyCocartesian_of_counit hr hr' adj adjd t ht _ c₁ g hgc

include hr hr' hlift hA hT in
/-- **Relative right adjoints are linear.**  A functor over `𝒜` with a natural counit that is,
at each object, that of a right adjoint on the fibre preserves cocartesian arrows if the mates
at the words through which all arrows to `o` factor are invertible. -/
theorem isStronglyCocartesian_map_of_counits (e : ∀ N : 𝒩, F.toFunctor.obj (K.obj N) ⟶ N)
    (hnat : ∀ {N N' : 𝒩} (φ : N ⟶ N'), F.toFunctor.map (K.map φ) ≫ e N' = e N ≫ φ)
    {G : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o} (adj : F.fibreFunctor ⊣ G)
    (hU₀ : ∀ m : (r' ⋙ q).Fiber o,
      ∃ u : K.obj (Fiber.fiberInclusion.obj m) ≅ Fiber.fiberInclusion.obj (G.obj m),
        (r ⋙ q).IsHomLift (𝟙 o) u.hom ∧
          F.toFunctor.map u.hom ≫ Fiber.fiberInclusion.map (adj.counit.app m) =
            e (Fiber.fiberInclusion.obj m))
    (hU : ∀ N : 𝒩, ∃ (Gd : (r' ⋙ q).Fiber ((r' ⋙ q).obj N) ⥤ (r ⋙ q).Fiber ((r' ⋙ q).obj N))
      (adjd : F.fibreFunctor ⊣ Gd)
      (u : K.obj N ≅ Fiber.fiberInclusion.obj (Gd.obj (Fiber.mk rfl))),
        (r ⋙ q).IsHomLift (𝟙 ((r' ⋙ q).obj N)) u.hom ∧
          F.toFunctor.map u.hom ≫
            Fiber.fiberInclusion.map (adjd.counit.app (Fiber.mk rfl)) = e N)
    (hfac : ∀ {d : 𝒟} (s : d ⟶ o), ∃ (d₁ : 𝒟) (ψ : d ⟶ d₁) (s₁ t₁ : d₁ ⟶ o),
      T t₁ ∧ T (ψ ≫ t₁) ∧ ψ ≫ s₁ = s ∧
        ∀ W : Word q o T, (⟨q.obj W.obj, W.s, W.t⟩ : Σ d, (d ⟶ o) × (d ⟶ o)) = ⟨d₁, s₁, t₁⟩ →
          ∀ m, IsIso (adj.homEquiv ((act hr W).obj (G.obj m)) ((act hr' W).obj m)
            ((F.compIso hr hr' W).hom.app (G.obj m) ≫ (act hr' W).map (adj.counit.app m))))
    {R S : 𝒟} (f : R ⟶ S) {N N' : 𝒩} (φ : N ⟶ N') (hφ : (r' ⋙ q).IsStronglyCocartesian f φ) :
    (r ⋙ q).IsStronglyCocartesian f (K.map φ) := by
  refine isStronglyCocartesian_map_of_vertices hr hr' K hlift hA hT ?_ ?_ f φ hφ
  · exact F.isStronglyCocartesian_map_of_counit_last hr hr' K hlift e hnat adj hU₀ hU
  · intro d s
    obtain ⟨d₁, ψ, s₁, t₁, ht₁, hψt, hs, hmate⟩ := hfac s
    refine ⟨d₁, ψ, s₁, t₁, ht₁, hψt, hs, fun {N z} c hc => ?_⟩
    obtain rfl := domain_eq (r' ⋙ q) s₁ c
    refine F.isStronglyCocartesian_map_of_transpose K hlift e hnat adj hU₀ hU s₁
      (Fiber.mk (codomain_eq (r' ⋙ q) s₁ c)) c hc fun Gd adjd g hg hgc => ?_
    have : (r' ⋙ q).IsStronglyCocartesian s₁
        (a := N) (b := Fiber.fiberInclusion.obj (Fiber.mk (codomain_eq (r' ⋙ q) s₁ c))) c := hc
    let c₁ : N ⟶ Fiber.fiberInclusion.obj (Fiber.mk (codomain_eq (r' ⋙ q) s₁ c)) := c
    exact F.isStronglyCocartesian_of_isIso_mate hr hr' adj N ht₁ adjd (hmate _ rfl) c₁ g hgc

end LinearHom

namespace LinearHom

variable (hr : IsTensored q r o T) (hr' : IsTensored q r' o T) (F : LinearHom q r r')
  (hT : ∀ d : 𝒟, ∃ t : d ⟶ o, T t)
  (hL : ∀ d : 𝒟, ∃ Ld : (r' ⋙ q).Fiber d ⥤ (r ⋙ q).Fiber d, Nonempty (Ld ⊣ F.fibreFunctor))
  {L : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o} (adj : L ⊣ F.fibreFunctor)
  (hfac : ∀ {d : 𝒟} (s : d ⟶ o), ∃ (d₁ : 𝒟) (ψ : d ⟶ d₁) (s₁ t₁ : d₁ ⟶ o),
    T t₁ ∧ T (ψ ≫ t₁) ∧ ψ ≫ s₁ = s ∧
      ∀ W : Word q o T, (⟨q.obj W.obj, W.s, W.t⟩ : Σ d, (d ⟶ o) × (d ⟶ o)) = ⟨d₁, s₁, t₁⟩ →
        ∀ m, IsIso ((adj.homEquiv ((act hr' W).obj m) ((act hr W).obj (L.obj m))).symm
          ((act hr' W).map (adj.unit.app m) ≫ (F.compIso hr hr' W).inv.app (L.obj m))))

/-- Two arrows out of a value of a left adjoint that agree after the unit are equal if one of
them is cocartesian. -/
theorem eq_of_unit_comp_map {R S : 𝒟} {f : R ⟶ S} {Ld : (r' ⋙ q).Fiber R ⥤ (r ⋙ q).Fiber R}
    (adjd : Ld ⊣ F.fibreFunctor) {Ld' : (r' ⋙ q).Fiber S ⥤ (r ⋙ q).Fiber S}
    (adjd' : Ld' ⊣ F.fibreFunctor) {n : (r' ⋙ q).Fiber R} {n' : (r' ⋙ q).Fiber S}
    (c : Fiber.fiberInclusion.obj n ⟶ Fiber.fiberInclusion.obj n')
    [(r' ⋙ q).IsStronglyCocartesian f c]
    (g g' : Fiber.fiberInclusion.obj (Ld.obj n) ⟶ Fiber.fiberInclusion.obj (Ld'.obj n'))
    [(r ⋙ q).IsStronglyCocartesian f g] [(r ⋙ q).IsHomLift f g']
    (h : Fiber.fiberInclusion.map (adjd.unit.app n) ≫ F.toFunctor.map g =
      c ≫ Fiber.fiberInclusion.map (adjd'.unit.app n'))
    (h' : Fiber.fiberInclusion.map (adjd.unit.app n) ≫ F.toFunctor.map g' =
      c ≫ Fiber.fiberInclusion.map (adjd'.unit.app n')) : g' = g := by
  let au := IsStronglyCocartesian.map (r ⋙ q) f g (g := 𝟙 S) (comp_id f).symm g'
  let a : Ld'.obj n' ⟶ Ld'.obj n' := ⟨au, inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 S) au)⟩
  have ha : g ≫ au = g' := IsStronglyCocartesian.fac (r ⋙ q) f g (comp_id f).symm g'
  suffices a = 𝟙 _ by
    rw [← ha, show au = 𝟙 _ from congrArg Subtype.val this]
    exact comp_id g
  refine (adjd'.homEquiv _ _).injective ?_
  rw [adjd'.homEquiv_unit, adjd'.homEquiv_unit, CategoryTheory.Functor.map_id]
  refine Eq.trans ?_ (comp_id _).symm
  refine Fiber.hom_ext (@IsStronglyCocartesian.ext _ _ _ _ (r' ⋙ q) _ _ _ _ f c _ _ _ (𝟙 S)
    _ _ (adjd'.unit.app n' ≫ F.fibreFunctor.map a).2 (adjd'.unit.app n').2 ?_)
  let η₁ : Fiber.fiberInclusion.obj n ⟶ F.toFunctor.obj (Fiber.fiberInclusion.obj (Ld.obj n)) :=
    Fiber.fiberInclusion.map (adjd.unit.app n)
  let η₂ : Fiber.fiberInclusion.obj n' ⟶ F.toFunctor.obj (Fiber.fiberInclusion.obj (Ld'.obj n')) :=
    Fiber.fiberInclusion.map (adjd'.unit.app n')
  have e₁ : η₁ ≫ F.toFunctor.map g = c ≫ η₂ := h
  have e₂ : η₁ ≫ F.toFunctor.map g' = c ≫ η₂ := h'
  change c ≫ η₂ ≫ F.toFunctor.map au = c ≫ η₂
  rw [← assoc, ← e₁, assoc, ← F.toFunctor.map_comp, ha, e₂, e₁]

include hr hr' hT hL hfac in
/-- **Left adjoints on the fibres commute with transport.**  If the mates at the words through
which all arrows to `o` factor are invertible, the units induce a cocartesian arrow along every
arrow of the base. -/
theorem exists_isStronglyCocartesian_of_units {R S : 𝒟} (f : R ⟶ S)
    {Ld : (r' ⋙ q).Fiber R ⥤ (r ⋙ q).Fiber R} (adjd : Ld ⊣ F.fibreFunctor)
    {Ld' : (r' ⋙ q).Fiber S ⥤ (r ⋙ q).Fiber S} (adjd' : Ld' ⊣ F.fibreFunctor)
    {n : (r' ⋙ q).Fiber R} {n' : (r' ⋙ q).Fiber S}
    (c : Fiber.fiberInclusion.obj n ⟶ Fiber.fiberInclusion.obj n')
    (hc : (r' ⋙ q).IsStronglyCocartesian f c) :
    ∃ g : Fiber.fiberInclusion.obj (Ld.obj n) ⟶ Fiber.fiberInclusion.obj (Ld'.obj n'),
      (r ⋙ q).IsStronglyCocartesian f g ∧
        Fiber.fiberInclusion.map (adjd.unit.app n) ≫ F.toFunctor.map g =
          c ≫ Fiber.fiberInclusion.map (adjd'.unit.app n') := by
  -- reduction to arrows to `o`
  have red : ∀ {R S : 𝒟} (f : R ⟶ S) (t : S ⟶ o), T t →
      ∀ {Ld : (r' ⋙ q).Fiber R ⥤ (r ⋙ q).Fiber R} (adjd : Ld ⊣ F.fibreFunctor)
      {Ld' : (r' ⋙ q).Fiber S ⥤ (r ⋙ q).Fiber S} (adjd' : Ld' ⊣ F.fibreFunctor)
      {n : (r' ⋙ q).Fiber R} {n' : (r' ⋙ q).Fiber S}
      (c : Fiber.fiberInclusion.obj n ⟶ Fiber.fiberInclusion.obj n'),
      (r' ⋙ q).IsStronglyCocartesian f c →
      (∀ {z : (r' ⋙ q).Fiber o} (c' : Fiber.fiberInclusion.obj n ⟶ Fiber.fiberInclusion.obj z),
        (r' ⋙ q).IsStronglyCocartesian (f ≫ t) c' →
        ∃ g : Fiber.fiberInclusion.obj (Ld.obj n) ⟶ Fiber.fiberInclusion.obj (L.obj z),
          (r ⋙ q).IsStronglyCocartesian (f ≫ t) g ∧
            Fiber.fiberInclusion.map (adjd.unit.app n) ≫ F.toFunctor.map g =
              c' ≫ Fiber.fiberInclusion.map (adj.unit.app z)) →
      ∃ g : Fiber.fiberInclusion.obj (Ld.obj n) ⟶ Fiber.fiberInclusion.obj (Ld'.obj n'),
        (r ⋙ q).IsStronglyCocartesian f g ∧
          Fiber.fiberInclusion.map (adjd.unit.app n) ≫ F.toFunctor.map g =
            c ≫ Fiber.fiberInclusion.map (adjd'.unit.app n') := by
    intro R S f t ht Ld adjd Ld' adjd' n n' c hc h
    obtain ⟨z, c₁, hc₁⟩ := hr'.exists_cocartesian' (Fiber.fiberInclusion.obj n') n'.2 t
    let z₀ : (r' ⋙ q).Fiber o := Fiber.mk (codomain_eq (r' ⋙ q) t c₁)
    let c₂ : Fiber.fiberInclusion.obj n' ⟶ Fiber.fiberInclusion.obj z₀ := c₁
    have hc₂ : (r' ⋙ q).IsStronglyCocartesian t c₂ := hc₁
    obtain ⟨g₁, hg₁, hg₁'⟩ := h (c ≫ c₂) inferInstance
    obtain ⟨tR, htR⟩ := hT R
    obtain ⟨zR, cR, hcR⟩ := hr'.exists_cocartesian' (Fiber.fiberInclusion.obj n) n.2 tR
    let cR₂ : Fiber.fiberInclusion.obj n ⟶
        Fiber.fiberInclusion.obj (Fiber.mk (codomain_eq (r' ⋙ q) tR cR)) := cR
    have : (r' ⋙ q).IsStronglyCocartesian tR cR₂ := hcR
    let x := Fiber.fiberInclusion.obj (Ld.obj n)
    let x' := Fiber.fiberInclusion.obj (Ld'.obj n')
    let η₁ : Fiber.fiberInclusion.obj n ⟶ F.toFunctor.obj x :=
      Fiber.fiberInclusion.map (adjd.unit.app n)
    let η₂ : Fiber.fiberInclusion.obj n' ⟶ F.toFunctor.obj x' :=
      Fiber.fiberInclusion.map (adjd'.unit.app n')
    have hη₁ : IsIso (r'.map η₁) := F.isIso_map_unit hr hr' adj adjd tR htR n cR₂
    have hη₂ : IsIso (r'.map η₂) := F.isIso_map_unit hr hr' adj adjd' t ht n' c₂
    obtain ⟨-, g₂, hg₂, hg₂'⟩ := F.exists_cotranspose hr hr' adj adjd' t ht n' c₂
    let i : r'.obj (Fiber.fiberInclusion.obj n) ≅ r.obj x :=
      asIso (r'.map η₁ ≫ F.overIso.hom.app x)
    let i' : r'.obj (Fiber.fiberInclusion.obj n') ≅ r.obj x' :=
      asIso (r'.map η₂ ≫ F.overIso.hom.app x')
    have h₁ : (r' ⋙ q).IsHomLift (𝟙 R) η₁ := (adjd.unit.app n).2
    have h₂ : (r' ⋙ q).IsHomLift (𝟙 S) η₂ := (adjd'.unit.app n').2
    have hi₁ : q.IsHomLift (𝟙 R) (r'.map η₁) := SegalAction.isHomLift_map _ _
    have hi₂ : q.IsHomLift (𝟙 S) (r'.map η₂) := SegalAction.isHomLift_map _ _
    have hx := F.isHomLift_app x (Ld.obj n).2
    have hx' := F.isHomLift_app x' (Ld'.obj n').2
    have hil : q.IsHomLift (𝟙 R) i.hom :=
      inferInstanceAs (q.IsHomLift (𝟙 R) (r'.map η₁ ≫ F.overIso.hom.app x))
    have hil' : q.IsHomLift (𝟙 S) i'.hom :=
      inferInstanceAs (q.IsHomLift (𝟙 S) (r'.map η₂ ≫ F.overIso.hom.app x'))
    have hilinv : q.IsHomLift (𝟙 R) i.inv := inferInstance
    have := hr'.map_cocartesian f c hc
    have := IsStronglyCocartesian.of_isIso q (𝟙 R) i.inv
    have := IsStronglyCocartesian.of_isIso q (𝟙 S) i'.hom
    have hgA : q.IsStronglyCocartesian (𝟙 R ≫ f ≫ 𝟙 S) (i.inv ≫ r'.map c ≫ i'.hom) :=
      inferInstance
    rw [id_comp, comp_id] at hgA
    obtain ⟨g, ⟨hgr, hgg⟩, -⟩ := hr.existsUnique_lift t ht g₂ hg₂ f
      (i.inv ≫ r'.map c ≫ i'.hom) g₁ hgA.toIsHomLift hg₁.toIsHomLift
    have : q.IsHomLift f (r.map g) := hgr ▸ hgA.toIsHomLift
    have hgl : (r ⋙ q).IsHomLift f g := isHomLift_of_map f g
    refine ⟨g, hr.isStronglyCocartesian_of_comp f t ht g g₂ (hgr ▸ hgA)
      (hgg ▸ hg₁), ?_⟩
    change η₁ ≫ F.toFunctor.map g = c ≫ η₂
    have := F.map_cocartesian t g₂ hg₂
    have hl : (r' ⋙ q).IsHomLift f (η₁ ≫ F.toFunctor.map g) := by
      have := F.isHomLift_map f g
      rw [← id_comp f]
      infer_instance
    have hl' : q.IsHomLift f (r'.map (η₁ ≫ F.toFunctor.map g)) := SegalAction.isHomLift_map _ _
    obtain ⟨_, -, huniq⟩ := hr'.existsUnique_lift t ht (F.toFunctor.map g₂) this f
      (r'.map (η₁ ≫ F.toFunctor.map g))
      ((η₁ ≫ F.toFunctor.map g) ≫ F.toFunctor.map g₂) hl' inferInstance
    refine (huniq _ ⟨rfl, rfl⟩).trans (huniq _ ⟨?_, ?_⟩).symm
    · rw [r'.map_comp, r'.map_comp, ← cancel_mono (F.overIso.hom.app x'), assoc, assoc, F.map_eq,
        hgr]
      simp [i, i']
    · have e₁ : η₁ ≫ F.toFunctor.map g₁ = (c ≫ c₂) ≫ Fiber.fiberInclusion.map (adj.unit.app z₀) :=
        hg₁'
      have e₂ : η₂ ≫ F.toFunctor.map g₂ = c₂ ≫ Fiber.fiberInclusion.map (adj.unit.app z₀) :=
        hg₂'
      rw [assoc, e₂, assoc, ← F.toFunctor.map_comp, hgg, e₁, assoc]
      rfl
  obtain ⟨t, ht⟩ := hT S
  refine red f t ht adjd adjd' c hc fun {z} c' hc' => ?_
  obtain ⟨d₁, ψ, s₁, t₁, ht₁, hψt, hs, hmate⟩ := hfac (f ≫ t)
  obtain ⟨M₁, c₁, hc₁⟩ := hr'.exists_cocartesian' (Fiber.fiberInclusion.obj n) n.2 ψ
  obtain rfl := codomain_eq (r' ⋙ q) ψ c₁
  obtain ⟨Ld₁, ⟨adjd₁⟩⟩ := hL ((r' ⋙ q).obj M₁)
  let M₀ : (r' ⋙ q).Fiber ((r' ⋙ q).obj M₁) := Fiber.mk rfl
  obtain ⟨g₁, hg₁, hg₁'⟩ := red ψ t₁ ht₁ adjd adjd₁ (n' := M₀) c₁ hc₁ fun {w} c₂ hc₂ =>
    (F.exists_cotranspose hr hr' adj adjd _ hψt n c₂).2
  let c₂ : M₁ ⟶ Fiber.fiberInclusion.obj z :=
    IsStronglyCocartesian.map (r' ⋙ q) ψ c₁ (g := s₁) hs.symm c'
  have hcc : c₁ ≫ c₂ = c' := IsStronglyCocartesian.fac (r' ⋙ q) ψ c₁ hs.symm c'
  have hc₁' : (r' ⋙ q).IsStronglyCocartesian ψ (a := Fiber.fiberInclusion.obj n) c₁ := hc₁
  have : (r' ⋙ q).IsStronglyCocartesian (ψ ≫ s₁) (c₁ ≫ c₂) := by rw [hcc, hs]; exact hc'
  have hc₂ : (r' ⋙ q).IsStronglyCocartesian s₁ c₂ :=
    IsStronglyCocartesian.of_comp (p := r' ⋙ q) (f := ψ) (φ := c₁)
  obtain ⟨g₂, hg₂, hg₂'⟩ := F.exists_isStronglyCocartesian_of_isIso_leftMate hr hr' adj M₁ ht₁
    adjd₁ (hmate ⟨r'.obj M₁, s₁, t₁, ht₁⟩ rfl) c₂
  refine ⟨g₁ ≫ g₂, by rw [← hs]; infer_instance, ?_⟩
  let η₀ : Fiber.fiberInclusion.obj n ⟶ F.toFunctor.obj (Fiber.fiberInclusion.obj (Ld.obj n)) :=
    Fiber.fiberInclusion.map (adjd.unit.app n)
  let η₁ : M₁ ⟶ F.toFunctor.obj (Fiber.fiberInclusion.obj (Ld₁.obj M₀)) :=
    Fiber.fiberInclusion.map (adjd₁.unit.app M₀)
  have e₁ : η₀ ≫ F.toFunctor.map g₁ = c₁ ≫ η₁ := hg₁'
  have e₂ : η₁ ≫ F.toFunctor.map g₂ = c₂ ≫ Fiber.fiberInclusion.map (adj.unit.app z) := hg₂'
  change η₀ ≫ F.toFunctor.map (g₁ ≫ g₂) = c' ≫ Fiber.fiberInclusion.map (adj.unit.app z)
  rw [F.toFunctor.map_comp, reassoc_of% e₁, e₂]
  exact (assoc _ _ _).symm.trans (congrArg (· ≫ _) hcc)

include hr hr' hT hL hfac in
/-- An arrow into a value of `F` that is cocartesian transport of a unit has an invertible
transpose. -/
theorem isIso_of_units {R S : 𝒟} (f : R ⟶ S)
    {Ld : (r' ⋙ q).Fiber R ⥤ (r ⋙ q).Fiber R} (adjd : Ld ⊣ F.fibreFunctor)
    {Ld' : (r' ⋙ q).Fiber S ⥤ (r ⋙ q).Fiber S} (adjd' : Ld' ⊣ F.fibreFunctor)
    {n : (r' ⋙ q).Fiber R} {n' : (r' ⋙ q).Fiber S} {y : (r ⋙ q).Fiber S}
    (c : Fiber.fiberInclusion.obj n ⟶ Fiber.fiberInclusion.obj n')
    (hc : (r' ⋙ q).IsStronglyCocartesian f c)
    (w : Fiber.fiberInclusion.obj (Ld.obj n) ⟶ Fiber.fiberInclusion.obj y)
    [(r ⋙ q).IsStronglyCocartesian f w] (e : n' ⟶ F.fibreFunctor.obj y)
    (he : Fiber.fiberInclusion.map (adjd.unit.app n) ≫ F.toFunctor.map w =
      c ≫ Fiber.fiberInclusion.map e) :
    IsIso ((adjd'.homEquiv n' y).symm e) := by
  obtain ⟨g, hg, hg'⟩ :=
    F.exists_isStronglyCocartesian_of_units hr hr' hT hL adj hfac f adjd adjd' c hc
  let au := IsStronglyCocartesian.map (r ⋙ q) f g (g := 𝟙 S) (comp_id f).symm w
  let a : Ld'.obj n' ⟶ y := ⟨au, inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 S) au)⟩
  have ha : g ≫ au = w := IsStronglyCocartesian.fac (r ⋙ q) f g (comp_id f).symm w
  have : IsIso a := by
    let bu := IsStronglyCocartesian.map (r ⋙ q) f w (g := 𝟙 S) (comp_id f).symm g
    let b : y ⟶ Ld'.obj n' := ⟨bu, inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 S) bu)⟩
    have hb : w ≫ bu = g := IsStronglyCocartesian.fac (r ⋙ q) f w (comp_id f).symm g
    refine ⟨b, Fiber.hom_ext ?_, Fiber.hom_ext ?_⟩
    · refine @IsStronglyCocartesian.ext _ _ _ _ (r ⋙ q) _ _ _ _ f g hg _ _ (𝟙 S) _ _
        (a ≫ b).2 (𝟙 (Ld'.obj n') : _ ⟶ _).2 ?_
      change g ≫ au ≫ bu = g ≫ 𝟙 _
      rw [← assoc, ha, hb, comp_id]
    · refine @IsStronglyCocartesian.ext _ _ _ _ (r ⋙ q) _ _ _ _ f w ‹_› _ _ (𝟙 S) _ _
        (b ≫ a).2 (𝟙 y : _ ⟶ _).2 ?_
      change w ≫ bu ≫ au = w ≫ 𝟙 _
      rw [← assoc, hb, ha, comp_id]
  suffices (adjd'.homEquiv n' y).symm e = a by rw [this]; infer_instance
  refine (adjd'.homEquiv n' y).injective ?_
  rw [Equiv.apply_symm_apply, adjd'.homEquiv_unit]
  refine Fiber.hom_ext (@IsStronglyCocartesian.ext _ _ _ _ (r' ⋙ q) _ _ _ _ f c hc _ _ (𝟙 S)
    _ _ e.2 (adjd'.unit.app n' ≫ F.fibreFunctor.map a).2 ?_)
  let η₁ : Fiber.fiberInclusion.obj n ⟶ F.toFunctor.obj (Fiber.fiberInclusion.obj (Ld.obj n)) :=
    Fiber.fiberInclusion.map (adjd.unit.app n)
  let η₂ : Fiber.fiberInclusion.obj n' ⟶ F.toFunctor.obj (Fiber.fiberInclusion.obj (Ld'.obj n')) :=
    Fiber.fiberInclusion.map (adjd'.unit.app n')
  have e₁ : η₁ ≫ F.toFunctor.map g = c ≫ η₂ := hg'
  change c ≫ Fiber.fiberInclusion.map e = c ≫ η₂ ≫ F.toFunctor.map au
  rw [← he, ← assoc c η₂, ← e₁, assoc, ← F.toFunctor.map_comp, ha]
  rfl

include hr hr' hT hL hfac in
/-- **Relative left adjoints are linear.**  A functor over `𝒜` with a natural unit that is, at
each object, that of a left adjoint on the fibre preserves cocartesian arrows if the mates at
the words through which all arrows to `o` factor are invertible. -/
theorem isStronglyCocartesian_map_of_units (K : 𝒩 ⥤ 𝒳)
    (hlift : ∀ {R S : 𝒟} (f : R ⟶ S) {N N' : 𝒩} (φ : N ⟶ N'),
      (r' ⋙ q).IsHomLift f φ → (r ⋙ q).IsHomLift f (K.map φ))
    (e : ∀ N : 𝒩, N ⟶ F.toFunctor.obj (K.obj N))
    (hnat : ∀ {N N' : 𝒩} (φ : N ⟶ N'), φ ≫ e N' = e N ≫ F.toFunctor.map (K.map φ))
    (hU : ∀ N : 𝒩, ∃ (Ld : (r' ⋙ q).Fiber ((r' ⋙ q).obj N) ⥤ (r ⋙ q).Fiber ((r' ⋙ q).obj N))
      (adjd : Ld ⊣ F.fibreFunctor)
      (u : Fiber.fiberInclusion.obj (Ld.obj (Fiber.mk rfl)) ≅ K.obj N),
        (r ⋙ q).IsHomLift (𝟙 ((r' ⋙ q).obj N)) u.hom ∧
          Fiber.fiberInclusion.map (adjd.unit.app (Fiber.mk rfl)) ≫ F.toFunctor.map u.hom = e N)
    {R S : 𝒟} (f : R ⟶ S) {N N' : 𝒩} (φ : N ⟶ N') (hφ : (r' ⋙ q).IsStronglyCocartesian f φ) :
    (r ⋙ q).IsStronglyCocartesian f (K.map φ) := by
  obtain rfl := domain_eq (r' ⋙ q) f φ
  obtain rfl := codomain_eq (r' ⋙ q) f φ
  obtain ⟨Ld, adjd, u, hu, hue⟩ := hU N
  obtain ⟨Ld', adjd', v, hv, hve⟩ := hU N'
  let n : (r' ⋙ q).Fiber ((r' ⋙ q).obj N) := Fiber.mk rfl
  let n' : (r' ⋙ q).Fiber ((r' ⋙ q).obj N') := Fiber.mk rfl
  let c : Fiber.fiberInclusion.obj n ⟶ Fiber.fiberInclusion.obj n' := φ
  have hc : (r' ⋙ q).IsStronglyCocartesian f c := hφ
  obtain ⟨g, hg, hg'⟩ :=
    F.exists_isStronglyCocartesian_of_units hr hr' hT hL adj hfac f adjd adjd' c hc
  have hKφ := hlift f φ hφ.toIsHomLift
  have hvinv : (r ⋙ q).IsHomLift (𝟙 ((r' ⋙ q).obj N')) v.inv := inferInstance
  let g' := u.hom ≫ K.map φ ≫ v.inv
  have hgl : (r ⋙ q).IsHomLift f g' := by
    have : (r ⋙ q).IsHomLift (𝟙 _ ≫ f ≫ 𝟙 _) g' := inferInstance
    rwa [id_comp, comp_id] at this
  let η₁ : N ⟶ F.toFunctor.obj (Fiber.fiberInclusion.obj (Ld.obj n)) :=
    Fiber.fiberInclusion.map (adjd.unit.app n)
  let η₂ : N' ⟶ F.toFunctor.obj (Fiber.fiberInclusion.obj (Ld'.obj n')) :=
    Fiber.fiberInclusion.map (adjd'.unit.app n')
  have hue' : η₁ ≫ F.toFunctor.map u.hom = e N := hue
  have hve' : η₂ ≫ F.toFunctor.map v.hom = e N' := hve
  have key : g' = g := F.eq_of_unit_comp_map (f := f) adjd adjd' c g g' hg' (by
    change η₁ ≫ F.toFunctor.map g' = φ ≫ η₂
    simp only [g', Functor.map_comp]
    rw [reassoc_of% hue', ← assoc, ← hnat, assoc, ← hve', assoc, ← F.toFunctor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, comp_id])
  have hg'' : (r ⋙ q).IsStronglyCocartesian f g' := key ▸ hg
  have := IsStronglyCocartesian.of_isIso (r ⋙ q) (𝟙 ((r' ⋙ q).obj N)) u.inv
  have := IsStronglyCocartesian.of_isIso (r ⋙ q) (𝟙 ((r' ⋙ q).obj N')) v.hom
  have hcomp : (r ⋙ q).IsStronglyCocartesian (𝟙 _ ≫ f ≫ 𝟙 _) (u.inv ≫ g' ≫ v.hom) :=
    inferInstance
  rw [id_comp, comp_id] at hcomp
  simpa [g'] using hcomp

end LinearHom

end CategoryTheory.SegalAction
