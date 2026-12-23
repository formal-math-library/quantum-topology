import Canon.Lemmas.ComplementaryLemmas.Spectral.FunctorRetraction
import Canon.Lemmas.ComplementaryLemmas.Spectral.TensorOfRetraction
import Canon.Lemmas.ComplementaryLemmas.Spectral.TypeFamily
import Canon.Lemmas.SatakeTheory.NerveCartesian

/-!
# The coproduct of the opposite of the category of types

The opposite of the category of types is symmetric monoidal with the product of types, which is its
coproduct. Its tuples are the finite families of types.

## Main definitions

* `ComplementaryLemmas.TypeFamily.presentation`
-/

noncomputable section

open CategoryTheory Limits Simplicial SSet Opposite

namespace ComplementaryLemmas

namespace TypeFamily

/-- The product of the members of a family. -/
def prod : TypeFamily ⥤ Typeᵒᵖ where
  obj A := op (∀ i, A.ty i)
  map f := (TypeCat.ofHom fun z i => f.fn i fun j _ => z j).op

/-- The product, on the families over finite pointed sets. -/
abbrev prodOver : AsSmall.{1} TypeFamily ⥤ Typeᵒᵖ := AsSmall.down ⋙ prod

theorem n_eq_one (a : Functor.Fiber overFin opOne.{1}) : (AsSmall.down.obj a.1).n = 1 :=
  congrArg (fun x : (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ => (ULift.down (unop x) : ℕ)) a.2

/-- A family of one type. -/
abbrev one (A : Fin 1 → Type) : AsSmall.{1} TypeFamily := AsSmall.up.obj ⟨1, A⟩

theorem base_eq_id {A B : Fin 1 → Type} (f : one A ⟶ one B)
    (hf : overFin.IsHomLift (𝟙 opOne.{1}) f) : (AsSmall.down.map f).base = 𝟙 _ := by
  exact (congrArg (fun x : opOne.{1} ⟶ opOne.{1} => AsSmall.down.map x.unop)
    (@IsHomLift.eq_of_isHomLift _ _ _ _ overFin (one A) (one B) (𝟙 opOne.{1}) f hf)).symm

instance : (Functor.Fiber.fiberInclusion ⋙ prodOver :
    Functor.Fiber overFin opOne.{1} ⥤ Typeᵒᵖ).Faithful where
  map_injective {a b f g} h := by
    have ha := n_eq_one a
    have hb := n_eq_one b
    obtain ⟨⟨⟨n, A⟩⟩, ha'⟩ := a
    obtain ⟨⟨⟨m, B⟩⟩, hb'⟩ := b
    obtain rfl : n = 1 := ha
    obtain rfl : m = 1 := hb
    obtain ⟨⟨⟨b, f⟩⟩, hf⟩ := f
    obtain ⟨⟨⟨b', g⟩⟩, hg⟩ := g
    obtain rfl : b = 𝟙 _ := base_eq_id (A := A) (B := B) ⟨⟨b, f⟩⟩ hf
    obtain rfl : b' = 𝟙 _ := base_eq_id (A := A) (B := B) ⟨⟨b', g⟩⟩ hg
    refine Subtype.ext (ULift.ext _ _ (Hom.ext' rfl fun i z => ?_))
    exact congrFun (congrArg (fun x : op (∀ i, A i) ⟶ op (∀ i, B i) =>
      (TypeCat.Hom.hom x.unop).toFun fun j =>
        z j (congrArg some (Subsingleton.elim (α := Fin 1) j i))) h) i

instance : (Functor.Fiber.fiberInclusion ⋙ prodOver :
    Functor.Fiber overFin opOne.{1} ⥤ Typeᵒᵖ).Full where
  map_surjective {a b} h := by
    have ha := n_eq_one a
    have hb := n_eq_one b
    obtain ⟨⟨⟨n, A⟩⟩, ha'⟩ := a
    obtain ⟨⟨⟨m, B⟩⟩, hb'⟩ := b
    obtain rfl : n = 1 := ha
    obtain rfl : m = 1 := hb
    let f : (⟨1, A⟩ : TypeFamily) ⟶ ⟨1, B⟩ := ⟨𝟙 _, fun i z => h.unop (fun j =>
      z j (congrArg some (Subsingleton.elim (α := Fin 1) j i))) i⟩
    exact ⟨⟨AsSmall.up.map f, IsHomLift.map overFin (AsSmall.up.map f)⟩, rfl⟩

instance : (Functor.Fiber.fiberInclusion ⋙ prodOver :
    Functor.Fiber overFin opOne.{1} ⥤ Typeᵒᵖ).EssSurj where
  mem_essImage A := ⟨⟨AsSmall.up.obj ⟨1, fun _ => A.unop⟩, rfl⟩,
    ⟨(Equiv.toIso (Equiv.funUnique (Fin 1) A.unop).symm).op⟩⟩

instance : (Functor.Fiber.fiberInclusion ⋙ prodOver :
    Functor.Fiber overFin opOne.{1} ⥤ Typeᵒᵖ).IsEquivalence where

/-- The retraction of finite families onto families of one type, given by the product. -/
theorem exists_retraction : ∃ T : AsSmall.{1} TypeFamily ⥤ Functor.Fiber overFin opOne.{1},
    Functor.Fiber.fiberInclusion ⋙ T = 𝟭 _ ∧
      Nonempty (T ⋙ Functor.Fiber.fiberInclusion ⋙ prodOver ≅ prodOver) :=
  exists_functor_comp_eq_id _ Functor.Fiber.fiberInclusion_obj_inj prodOver

/-- A function through which every function factors uniquely is bijective. -/
theorem bijective_of_existsUnique {X Y : Type} (F : Y → X)
    (h : ∀ (T : Type) (g : Y → T), ∃! k : X → T, ∀ y, k (F y) = g y) : Function.Bijective F := by
  obtain ⟨k, hk, -⟩ := h Y id
  refine ⟨Function.LeftInverse.injective hk, fun x => ⟨k x, ?_⟩⟩
  obtain ⟨l, hl, hl'⟩ := h X F
  have h1 : F ∘ k = l := hl' _ fun y => congrArg F (hk y)
  have h2 : id = l := hl' _ fun y => rfl
  exact congrFun (h1.trans h2.symm) x

theorem fold_eq {n : ℕ} (j : Fin n) (i : Fin 1) :
    (FinBasedSet.fold n).hom.hom.toFun (some j) = some i := by
  change some (0 : Fin 1) = some i
  rw [Subsingleton.elim i 0]

/-- A Cartesian map over a fold map exhibits its source as the product. -/
theorem isIso_prodOver_map {x y : AsSmall.{1} TypeFamily} (n : ℕ) (f : x ⟶ y)
    (h : (nerveOver overFin).app _ (nerve.edgeMk f).edge = foldOpEdge.{1} n)
    (h' : IsCartesianEdge (nerveOver overFin) (nerve.edgeMk f).edge) :
    IsIso (prodOver.map f) := by
  obtain ⟨⟨k, X⟩⟩ := x
  obtain ⟨⟨m, Y⟩⟩ := y
  obtain ⟨⟨b, f⟩⟩ := f
  obtain rfl : k = 1 := congrArg (fun s : ComposableArrows (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ 1 =>
    (ULift.down (unop (s.obj 0)) : ℕ)) h
  obtain rfl : m = n := congrArg (fun s : ComposableArrows (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ 1 =>
    (ULift.down (unop (s.obj 1)) : ℕ)) h
  have hb : overFin.map (X := ⟨⟨1, X⟩⟩) (Y := ⟨⟨m, Y⟩⟩) ⟨⟨b, f⟩⟩ =
      (AsSmall.up.map (FinBasedSet.fold m)).op :=
    eq_of_heq (congr_arg_heq (fun s : ComposableArrows (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ 1 => s.hom) h)
  obtain rfl : b = FinBasedSet.fold m :=
    congrArg (fun s : opOne.{1} ⟶ op (AsSmall.up.obj (show FinBasedSet.Skel from m)) =>
      AsSmall.down.map s.unop) hb
  have h1 := (SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff overFin _).1 h'
  let F : (∀ j, Y j) → ∀ i, X i := fun z i => f i fun j _ => z j
  have hF : Function.Bijective F := bijective_of_existsUnique F fun T g => by
    let lift (k : (∀ i, X i) → T) : one (fun _ => T) ⟶ one X := ⟨⟨𝟙 _, fun i x => k fun j =>
      x j (congrArg some (Subsingleton.elim (α := Fin 1) j i))⟩⟩
    let g' : one (fun _ => T) ⟶ (⟨⟨m, Y⟩⟩ : AsSmall.{1} TypeFamily) :=
      ⟨⟨FinBasedSet.fold m, fun i z => g fun j => z j (fold_eq j i)⟩⟩
    have hlift (k : (∀ i, X i) → T) : lift k ≫ ⟨⟨FinBasedSet.fold m, f⟩⟩ = g' ↔
        ∀ z, k (F z) = g z :=
      ⟨fun h z => Hom.congr_fn (congrArg ULift.down h) (0 : Fin 1) fun j _ => z j,
        fun h => ULift.ext _ _ (Hom.ext' rfl fun i z => h fun j => z j (fold_eq j i))⟩
    obtain ⟨l, ⟨hl1, hl2⟩, hl3⟩ := h1 g' (𝟙 opOne.{1}) (Category.id_comp _)
    obtain ⟨k, rfl⟩ : ∃ k, lift k = l := by
      obtain ⟨⟨b, p⟩⟩ := l
      obtain rfl : b = 𝟙 _ := congrArg (fun s : opOne.{1} ⟶ opOne.{1} => AsSmall.down.map s.unop) hl1
      refine ⟨fun x => p (0 : Fin 1) fun j _ => x j, ULift.ext _ _ (Hom.ext' rfl fun i z => ?_)⟩
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rfl
    refine ⟨k, (hlift k).1 hl2, fun k' hk' => ?_⟩
    have h2 := hl3 (lift k') ⟨rfl, (hlift k').2 hk'⟩
    exact funext fun x => Hom.congr_fn (congrArg ULift.down h2) (0 : Fin 1) fun j _ => x j
  have h3 : IsIso (TypeCat.ofHom F) := (isIso_iff_bijective _).2 hF
  exact (inferInstance : IsIso (TypeCat.ofHom F).op)

/-- The opposite of the category of types, with its coproduct, as a symmetric monoidal
∞-category over finite pointed sets. -/
abbrev presentation : nerve (AsSmall.{1} TypeFamily) ⟶ nerve (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ :=
  nerveOver overFin

/-- The product of types, as a tensor product of tuples. -/
def tensor : TensorOfTuples presentation :=
  TensorOfTuples.ofFunctor overFin exists_retraction.choose exists_retraction.choose_spec.1
    fun {x y} n f h h' => by
      obtain ⟨θ⟩ := exists_retraction.choose_spec.2
      have := isIso_prodOver_map n f h h'
      have h1 : IsIso ((Functor.Fiber.fiberInclusion ⋙ prodOver).map
          (exists_retraction.choose.map f)) :=
        (NatIso.isIso_map_iff θ f).2 this
      exact isIso_of_reflects_iso _ (Functor.Fiber.fiberInclusion ⋙ prodOver)

end TypeFamily

end ComplementaryLemmas

end
