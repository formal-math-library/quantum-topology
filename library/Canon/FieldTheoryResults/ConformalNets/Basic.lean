/-
The three categories of finite conformal nets, defects and sectors.
-/
import Canon.ConformalNet.Sector
import Canon.ConformalNet.MuIndex
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Mathlib.CategoryTheory.Groupoid

/-!
# Finite conformal nets, defects and sectors as three categories

The cells of the 3-category of conformal nets form three categories: finite conformal nets with
their natural isomorphisms, defects with natural isomorphisms lying over isomorphisms of the two
nets, and sectors with intertwiners lying over isomorphisms of the two defects. Forgetful functors
give the two nets of a defect and the two defects of a sector.

## Main definitions

* `FieldTheoryResults.ConformalNets.NetIso`, `FieldTheoryResults.ConformalNets.FiniteNet`: the groupoid of finite
  conformal nets.
* `FieldTheoryResults.ConformalNets.DefectIsoOver`, `FieldTheoryResults.ConformalNets.Defect`,
  `FieldTheoryResults.ConformalNets.DefectObj`: the groupoid of defects.
* `FieldTheoryResults.ConformalNets.DefectSector`, `FieldTheoryResults.ConformalNets.SectorObj`,
  `FieldTheoryResults.ConformalNets.SectorHom`: the category of sectors.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- An isomorphism of nets: for each interval an isomorphism of von Neumann algebras, natural in
all embeddings. Between finite nets these are the natural isomorphisms by homomorphisms of functors
on intervals (`FieldTheoryResults.ConformalNets.existsUnique_netFunctors_map_eq_iff`). An antihomomorphism has
no tensor product with a homomorphism, unless one of the images is commutative
(`FieldTheoryResults.ConformalNets.commute_or_commute_of_tensor`).

See more: bdh-conformal-nets-iv p.7 -/
structure NetIso (A B : Net) where
  /-- The component at an interval. -/
  hom : ∀ I : Interval, NormalStarAlgHom (A.alg I).alg (B.alg I).alg
  /-- It is bijective. -/
  bijective : ∀ I, Function.Bijective (hom I).toStarAlgHom
  /-- It is natural. -/
  natural : ∀ {I J : Interval} (f : Interval.Emb I J) x, hom J (A.map f x) = B.map f (hom I x)

namespace NetIso

variable {A B C : Net}

/-- Isomorphisms of nets with the same components are equal. -/
theorem ext {α β : NetIso A B} (h : ∀ I x, α.hom I x = β.hom I x) : α = β := by
  obtain ⟨f, _, _⟩ := α
  obtain ⟨g, _, _⟩ := β
  obtain rfl : f = g := funext fun I => NormalStarAlgHom.ext (h I)
  rfl

/-- The identity isomorphism. -/
protected def id (A : Net) : NetIso A A :=
  ⟨fun I => NormalStarAlgHom.id (A.alg I).alg, fun _ => Function.bijective_id, fun _ _ => rfl⟩

/-- The composite of two isomorphisms, the first one applied first. -/
protected def comp (α : NetIso A B) (β : NetIso B C) : NetIso A C where
  hom I := (β.hom I).comp (α.hom I)
  bijective I := (β.bijective I).comp (α.bijective I)
  natural f x := by
    show β.hom _ (α.hom _ (A.map f x)) = C.map f (β.hom _ (α.hom _ x))
    rw [α.natural, β.natural]

/-- An isomorphism of nets has an inverse. -/
theorem exists_inverse (α : NetIso A B) :
    ∃ β : NetIso B A, α.comp β = NetIso.id A ∧ β.comp α = NetIso.id B := by
  choose σ hσ hσ' using fun I => (α.hom I).exists_inverse (α.bijective I)
  have h₁ : ∀ I x, σ I (α.hom I x) = x := fun I x => congrArg (fun f => f x) (hσ I)
  have h₂ : ∀ I y, α.hom I (σ I y) = y := fun I y => congrArg (fun f => f y) (hσ' I)
  refine ⟨⟨σ, fun I => ⟨Function.LeftInverse.injective (h₂ I),
    Function.RightInverse.surjective (h₁ I)⟩, fun {I J} f y => (α.bijective J).1 ?_⟩,
    ext h₁, ext h₂⟩
  show α.hom J (σ J (B.map f y)) = α.hom J (A.map f (σ I y))
  rw [h₂, α.natural, h₂]

end NetIso

/-- A finite conformal net: a conformal net that is a direct sum of finitely many irreducible
conformal nets of finite μ-index. These nets are functors on intervals, and their morphisms are the
natural isomorphisms by homomorphisms
(`FieldTheoryResults.ConformalNets.existsUnique_netFunctors_map_eq_iff`). The intervals are segments of the
line; these form a category equivalent to that of all smooth oriented intervals, the domain of the
source's nets (`Checks.ConformalIntervals.isEquivalence_toSmooth`). Every net extends to a functor
on all smooth oriented intervals, unique up to a unique isomorphism
(`ConformalNet.Net.exists_functor_intervals`).

See more: bdh-conformal-nets-iv p.7
See more: bdh-conformal-nets-iv p.6 -/
structure FiniteNet where
  /-- The net. -/
  net : Net
  /-- It is a conformal net. -/
  isConformal : net.IsConformal
  /-- It is finite. -/
  isFinite : net.IsFinite

/-- Finite conformal nets and their isomorphisms. -/
instance : Category FiniteNet where
  Hom A B := NetIso A.net B.net
  id A := NetIso.id A.net
  comp α β := α.comp β
  id_comp _ := NetIso.ext fun _ _ => rfl
  comp_id _ := NetIso.ext fun _ _ => rfl
  assoc _ _ _ := NetIso.ext fun _ _ => rfl

/-- The category of finite conformal nets is a groupoid. -/
instance : IsGroupoid FiniteNet where
  all_isIso α := ⟨α.exists_inverse⟩

variable {A A' A'' B B' B'' : Net} {D : BicolouredNet A B} {D' : BicolouredNet A' B'}
  {D'' : BicolouredNet A'' B''}

/-- An isomorphism of defects over isomorphisms `α` and `β` of their nets: a natural isomorphism
of functors on bicoloured intervals that is `α` on white intervals and `β` on black ones. These are
exactly the natural isomorphisms, by homomorphisms, of functors on all bicoloured intervals which
are `α` on the white and `β` on the black ones
(`FieldTheoryResults.ConformalNets.existsUnique_defectIsoOver_iff`).

See more: bdh-conformal-nets-iv p.8
Convention: natural isomorphisms only, the morphisms of the source's category of defects; its other natural transformations between defects are not used. -/
structure DefectIsoOver (α : NetIso A A') (β : NetIso B B') (D : BicolouredNet A B)
    (D' : BicolouredNet A' B') where
  /-- The component at a genuinely bicoloured interval. -/
  hom : ∀ I : BiInterval, NormalStarAlgHom (D.alg I).alg (D'.alg I).alg
  /-- It is bijective. -/
  bijective : ∀ I, Function.Bijective (hom I).toStarAlgHom
  /-- It is natural in bicoloured intervals. -/
  natural : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x,
    hom J (D.map f x) = D'.map f (hom I x)
  /-- It extends the first isomorphism of nets. -/
  natural_white : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) x,
    hom I (D.white g x) = D'.white g (α.hom K x)
  /-- It extends the second isomorphism of nets. -/
  natural_black : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) x,
    hom I (D.black g x) = D'.black g (β.hom K x)

namespace DefectIsoOver

/-- Isomorphisms of defects over the same isomorphisms with the same components are equal. -/
theorem ext {α : NetIso A A'} {β : NetIso B B'} {δ ε : DefectIsoOver α β D D'}
    (h : ∀ I x, δ.hom I x = ε.hom I x) : δ = ε := by
  obtain ⟨f, _, _, _, _⟩ := δ
  obtain ⟨g, _, _, _, _⟩ := ε
  obtain rfl : f = g := funext fun I => NormalStarAlgHom.ext (h I)
  rfl

/-- The identity isomorphism of a defect. -/
protected def id (D : BicolouredNet A B) : DefectIsoOver (NetIso.id A) (NetIso.id B) D D :=
  ⟨fun I => NormalStarAlgHom.id (D.alg I).alg, fun _ => Function.bijective_id, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- The composite of two isomorphisms of defects, the first one applied first. -/
protected def comp {α : NetIso A A'} {α' : NetIso A' A''} {β : NetIso B B'}
    {β' : NetIso B' B''} (δ : DefectIsoOver α β D D') (δ' : DefectIsoOver α' β' D' D'') :
    DefectIsoOver (α.comp α') (β.comp β') D D'' where
  hom I := (δ'.hom I).comp (δ.hom I)
  bijective I := (δ'.bijective I).comp (δ.bijective I)
  natural f x := by
    show δ'.hom _ (δ.hom _ (D.map f x)) = D''.map f (δ'.hom _ (δ.hom _ x))
    rw [δ.natural, δ'.natural]
  natural_white g x := by
    show δ'.hom _ (δ.hom _ (D.white g x)) = D''.white g (α'.hom _ (α.hom _ x))
    rw [δ.natural_white, δ'.natural_white]
  natural_black g x := by
    show δ'.hom _ (δ.hom _ (D.black g x)) = D''.black g (β'.hom _ (β.hom _ x))
    rw [δ.natural_black, δ'.natural_black]

/-- An isomorphism of defects has an inverse over inverse isomorphisms of the nets. -/
theorem exists_inverse {α : NetIso A A'} {α' : NetIso A' A} {β : NetIso B B'}
    {β' : NetIso B' B} (hα : α'.comp α = NetIso.id A') (hβ : β'.comp β = NetIso.id B')
    (δ : DefectIsoOver α β D D') :
    ∃ ε : DefectIsoOver α' β' D' D, (∀ I x, ε.hom I (δ.hom I x) = x) ∧
      ∀ I y, δ.hom I (ε.hom I y) = y := by
  choose σ hσ hσ' using fun I => (δ.hom I).exists_inverse (δ.bijective I)
  have h₁ : ∀ I x, σ I (δ.hom I x) = x := fun I x => congrArg (fun f => f x) (hσ I)
  have h₂ : ∀ I y, δ.hom I (σ I y) = y := fun I y => congrArg (fun f => f y) (hσ' I)
  have hw : ∀ K y, α.hom K (α'.hom K y) = y := fun K y =>
    congrArg (fun γ : NetIso A' A' => γ.hom K y) hα
  have hb : ∀ K y, β.hom K (β'.hom K y) = y := fun K y =>
    congrArg (fun γ : NetIso B' B' => γ.hom K y) hβ
  refine ⟨⟨σ, fun I => ⟨Function.LeftInverse.injective (h₂ I),
    Function.RightInverse.surjective (h₁ I)⟩, fun {I J} f y => (δ.bijective J).1 ?_,
    fun {K I} g y => (δ.bijective I).1 ?_, fun {K I} g y => (δ.bijective I).1 ?_⟩, h₁, h₂⟩
  · show δ.hom J (σ J (D'.map f y)) = δ.hom J (D.map f (σ I y))
    rw [h₂, δ.natural, h₂]
  · show δ.hom I (σ I (D'.white g y)) = δ.hom I (D.white g (α'.hom K y))
    rw [h₂, δ.natural_white, hw]
  · show δ.hom I (σ I (D'.black g y)) = δ.hom I (D.black g (β'.hom K y))
    rw [h₂, δ.natural_black, hb]

end DefectIsoOver

/-- A defect between two finite conformal nets, as the source defines it (*Conformal nets III*,
Definition 1.7), its algebras acting on separable spaces. Isotony concerns the genuinely bicoloured
intervals. If the maps of white and of black intervals had to be injective as well, the source's
theorem that every finite net has a dual would be false
(`FieldTheoryResults.ConformalNets.Defect.exists_dual_and_not_isFullyIsotonic`): in the symmetric monoidal
3-category of these narrower defects exactly the irreducible nonzero nets are values of framed field
theories (`FieldTheoryResults.ConformalNets.Defect.exists_framedFieldTheory_iff_isIrreducible`,
`FieldTheoryResults.ConformalNets.Defect.exists_dicategory_isFullyIsotonic`). The source's own evaluation of a
net is injective on white intervals only if the net is irreducible
(`FieldTheoryResults.ConformalNets.Defect.exists_isEvaluation_injective_white_iff`).

Every defect is injective on all intervals between summands of the two nets, and the other summands
act as zero (`FieldTheoryResults.ConformalNets.Defect.exists_isFullyIsotonic_toSummands`). Zero algebras are
allowed, as a fusion of nonzero defects can be zero
(`FieldTheoryResults.ConformalNets.exists_defects_fusion_subsingleton`).

The field theories take values in any given symmetric monoidal complete 3-fold Segal space that
presents this 3-category. That there is one isn't proved here.

See more: bdh-conformal-nets-iv p.8
See more: bdh-conformal-nets-iv p.6
Convention: separability of the spaces is standing in the source and is recorded as a field. -/
structure Defect (A B : FiniteNet) where
  /-- The functor on bicoloured intervals. -/
  net : BicolouredNet A.net B.net
  /-- It satisfies the axioms of a defect. -/
  isDefect : net.IsDefect
  /-- Its spaces are separable. -/
  separable : ∀ I, TopologicalSpace.SeparableSpace (net.alg I).space

/-- An object of the category of defects: two finite conformal nets and a defect from the first to
the second. The nets of a defect form a fibration, as in the source: isomorphisms of its two nets
with others give an isomorphic defect between these, over the given isomorphisms
(`FieldTheoryResults.ConformalNets.exists_lift_defect`). The bicoloured intervals are segments of the line;
these form a category equivalent to that of all genuinely bicoloured smooth intervals
(`Checks.ConformalIntervals.isEquivalence_toBicoloured`).

See more: bdh-conformal-nets-iv p.8 -/
structure DefectObj where
  /-- The net on the white side. -/
  src : FiniteNet
  /-- The net on the black side. -/
  tgt : FiniteNet
  /-- The defect. -/
  defect : Defect src tgt

/-- A morphism of defects: isomorphisms of the two nets and an isomorphism of the defects over them,
which together are a natural isomorphism of functors on all intervals
(`FieldTheoryResults.ConformalNets.existsUnique_defectFunctors_map_eq_iff`). Over the identities of the nets
these are the isomorphisms of defects between fixed nets
(`FieldTheoryResults.ConformalNets.DefectHom.existsUnique_over_id_iff`).

See more: bdh-conformal-nets-iv p.8 -/
structure DefectHom (X Y : DefectObj) where
  /-- The isomorphism of the nets on the white side. -/
  src : NetIso X.src.net Y.src.net
  /-- The isomorphism of the nets on the black side. -/
  tgt : NetIso X.tgt.net Y.tgt.net
  /-- The isomorphism of the defects over them. -/
  iso : DefectIsoOver src tgt X.defect.net Y.defect.net

/-- Morphisms of defects with the same three families of components are equal. -/
theorem DefectHom.ext {X Y : DefectObj} {f g : DefectHom X Y} (hs : f.src = g.src)
    (ht : f.tgt = g.tgt) (h : ∀ I x, f.iso.hom I x = g.iso.hom I x) : f = g := by
  obtain ⟨α, β, δ⟩ := f
  obtain ⟨α', β', ε⟩ := g
  cases hs
  cases ht
  exact congrArg (DefectHom.mk α β) (DefectIsoOver.ext h)

/-- Defects and their isomorphisms. -/
instance : Category DefectObj where
  Hom := DefectHom
  id X := ⟨NetIso.id X.src.net, NetIso.id X.tgt.net, DefectIsoOver.id X.defect.net⟩
  comp f g := ⟨f.src.comp g.src, f.tgt.comp g.tgt, f.iso.comp g.iso⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The category of defects is a groupoid. -/
instance : IsGroupoid DefectObj where
  all_isIso f := by
    obtain ⟨α, hα, hα'⟩ := f.src.exists_inverse
    obtain ⟨β, hβ, hβ'⟩ := f.tgt.exists_inverse
    obtain ⟨ε, h₁, h₂⟩ := f.iso.exists_inverse hα' hβ'
    exact ⟨⟨α, β, ε⟩, DefectHom.ext hα hβ h₁, DefectHom.ext hα' hβ' h₂⟩

/-- The net on the white side, as a functor. -/
def DefectObj.srcFunctor : DefectObj ⥤ FiniteNet where
  obj X := X.src
  map f := f.src

/-- The net on the black side, as a functor. -/
def DefectObj.tgtFunctor : DefectObj ⥤ FiniteNet where
  obj X := X.tgt
  map f := f.tgt

/-- A sector between two defects, on a separable space. For fixed defects the morphisms of sectors
are the bounded operators that commute with the actions
(`FieldTheoryResults.ConformalNets.SectorHom.existsUnique_over_id_iff`).

See more: bdh-conformal-nets-iv p.9
Convention: separability of the space is standing in the source and is recorded as a field. -/
structure DefectSector {A B : FiniteNet} (D E : Defect A B) where
  /-- The sector. -/
  sector : ConformalNet.Sector D.net E.net
  /-- Its space is separable. -/
  separable : TopologicalSpace.SeparableSpace sector.space

/-- An object of the category of sectors: two finite conformal nets, two defects between them and
a sector from the one to the other. The morphisms are the triples of the source, two morphisms of
defects that agree on the nets and an operator linear over them
(`FieldTheoryResults.ConformalNets.SectorHom.existsUnique_iff`).

See more: bdh-conformal-nets-iv p.9 -/
structure SectorObj where
  /-- The net on the white side. -/
  src : FiniteNet
  /-- The net on the black side. -/
  tgt : FiniteNet
  /-- The defect at the upper defect point. -/
  upper : Defect src tgt
  /-- The defect at the lower defect point. -/
  lower : Defect src tgt
  /-- The sector. -/
  sector : DefectSector upper lower

/-- A morphism of sectors: isomorphisms of the nets, isomorphisms of the two defects over them and
a bounded linear map that carries the action of each interval into the action of its image. These
are the triples of the source: an operator together with two morphisms of defects that agree on the
nets, over which it is linear (`FieldTheoryResults.ConformalNets.SectorHom.existsUnique_iff`). Over the
identities of the defects they are the operators that commute with the actions
(`FieldTheoryResults.ConformalNets.SectorHom.existsUnique_over_id_iff`).

See more: bdh-conformal-nets-iv p.18
See more: bdh-conformal-nets-iv p.9 -/
structure SectorHom (H K : SectorObj) where
  /-- The isomorphism of the nets on the white side. -/
  src : NetIso H.src.net K.src.net
  /-- The isomorphism of the nets on the black side. -/
  tgt : NetIso H.tgt.net K.tgt.net
  /-- The isomorphism of the upper defects. -/
  upper : DefectIsoOver src tgt H.upper.net K.upper.net
  /-- The isomorphism of the lower defects. -/
  lower : DefectIsoOver src tgt H.lower.net K.lower.net
  /-- The bounded linear map. -/
  toCLM : H.sector.sector.space →L[ℂ] K.sector.sector.space
  /-- It is linear over white intervals. -/
  comm_white : ∀ J h x, toCLM ∘L H.sector.sector.white J h x =
    K.sector.sector.white J h (src.hom J x) ∘L toCLM
  /-- It is linear over black intervals. -/
  comm_black : ∀ J h x, toCLM ∘L H.sector.sector.black J h x =
    K.sector.sector.black J h (tgt.hom J x) ∘L toCLM
  /-- It is linear over intervals around the upper defect point. -/
  comm_upper : ∀ I h x, toCLM ∘L H.sector.sector.upper I h x =
    K.sector.sector.upper I h (upper.hom I x) ∘L toCLM
  /-- It is linear over intervals around the lower defect point. -/
  comm_lower : ∀ I h x, toCLM ∘L H.sector.sector.lower I h x =
    K.sector.sector.lower I h (lower.hom I x) ∘L toCLM

/-- Morphisms of sectors with the same components are equal. -/
theorem SectorHom.ext {H K : SectorObj} {f g : SectorHom H K} (hs : f.src = g.src)
    (ht : f.tgt = g.tgt) (hu : ∀ I x, f.upper.hom I x = g.upper.hom I x)
    (hl : ∀ I x, f.lower.hom I x = g.lower.hom I x) (hT : f.toCLM = g.toCLM) : f = g := by
  obtain ⟨α, β, δ, ε, T, _, _, _, _⟩ := f
  obtain ⟨α', β', δ', ε', T', _, _, _, _⟩ := g
  cases hs
  cases ht
  obtain rfl : δ = δ' := DefectIsoOver.ext hu
  obtain rfl : ε = ε' := DefectIsoOver.ext hl
  cases hT
  rfl

/-- The identity morphism of a sector. -/
def SectorHom.id (H : SectorObj) : SectorHom H H :=
  ⟨NetIso.id H.src.net, NetIso.id H.tgt.net, DefectIsoOver.id H.upper.net,
    DefectIsoOver.id H.lower.net, ContinuousLinearMap.id ℂ _, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The composite of two morphisms of sectors, composed as maps. -/
def SectorHom.comp {H K L : SectorObj} (f : SectorHom H K) (g : SectorHom K L) :
    SectorHom H L where
  src := f.src.comp g.src
  tgt := f.tgt.comp g.tgt
  upper := f.upper.comp g.upper
  lower := f.lower.comp g.lower
  toCLM := g.toCLM ∘L f.toCLM
  comm_white J h x := by
    rw [ContinuousLinearMap.comp_assoc, f.comm_white, ← ContinuousLinearMap.comp_assoc,
      g.comm_white]
    rfl
  comm_black J h x := by
    rw [ContinuousLinearMap.comp_assoc, f.comm_black, ← ContinuousLinearMap.comp_assoc,
      g.comm_black]
    rfl
  comm_upper I h x := by
    rw [ContinuousLinearMap.comp_assoc, f.comm_upper, ← ContinuousLinearMap.comp_assoc,
      g.comm_upper]
    rfl
  comm_lower I h x := by
    rw [ContinuousLinearMap.comp_assoc, f.comm_lower, ← ContinuousLinearMap.comp_assoc,
      g.comm_lower]
    rfl

/-- Sectors and their morphisms. -/
instance : Category SectorObj where
  Hom := SectorHom
  id := SectorHom.id
  comp := SectorHom.comp
  id_comp f := SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) f.toCLM.comp_id
  comp_id f := SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) f.toCLM.id_comp
  assoc f g h := SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (ContinuousLinearMap.comp_assoc h.toCLM g.toCLM f.toCLM).symm

/-- The defect at the upper defect point, as a functor. -/
def SectorObj.upperFunctor : SectorObj ⥤ DefectObj where
  obj H := ⟨H.src, H.tgt, H.upper⟩
  map f := ⟨f.src, f.tgt, f.upper⟩

/-- The defect at the lower defect point, as a functor. -/
def SectorObj.lowerFunctor : SectorObj ⥤ DefectObj where
  obj H := ⟨H.src, H.tgt, H.lower⟩
  map f := ⟨f.src, f.tgt, f.lower⟩

end FieldTheoryResults.ConformalNets
