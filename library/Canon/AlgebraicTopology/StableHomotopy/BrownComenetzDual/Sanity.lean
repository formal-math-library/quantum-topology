import Canon.AlgebraicTopology.StableHomotopy.BrownComenetzDual
import Canon.Lemmas.Algebra.ComplexCharacter
import Canon.Lemmas.StableHomotopy.CharacterShift
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.StableHomotopy.PositiveStemCharacter
import Canon.Lemmas.StableHomotopy.Sphere
import Canon.Lemmas.StableHomotopy.StemCharacter

/-!
# Tests for the Brown–Comenetz-type dual spectrum

The pull-back of characters is computed on maps of spectra, is functorial and is additive in the
morphism, so that the universal property of `I_{ℂˣ}` only asks for bijections; a spectrum with the
universal property is unique up to a unique isomorphism of the homotopy category that matches the
characters, and the property is carried along such isomorphisms; its group `π_0` is the character
group of `π_0` of the sphere spectrum; its `n`-fold suspension has the universal property with
`π_0` replaced by `π_n`, and its group `π_{-n}` is the character group of `π_n` of the sphere
spectrum, and its homotopy groups in positive degrees are trivial; the point spectrum does not
have the property, and a spectrum with the property is not isomorphic to the point spectrum in
the homotopy category. The character `ε` is an isomorphism `π_0 I ≃ ℂˣ`, the group `π_0` of the
sphere spectrum being infinite cyclic on the class of the identity.

That such a spectrum exists is an instance of Brown representability, proved as
`SequentialSpectrum.exists_isBrownComenetzDual` in `Canon.Bridge.Proofs.StableHomotopy.AndersonDual`.
-/

namespace SequentialSpectrum

universe u

open CategoryTheory

variable {B B' I I' : SequentialSpectrum.{u}}

/-- The group `π_0` of the definition is in degree `0`: a term of its colimit is the homotopy
group `π_{2+j}` of the space of the same index `2 + j`. -/
theorem stage_zero_eq (j : ℕ) :
    B.Stage (Int.toNat 0) (Int.toNat (-0) + 2) j =
      HomotopyGroup (Fin (2 + j)) (B.space (2 + j)) (B.base (2 + j)) :=
  rfl

/-- The pulled back character on the class of an element of `π_{2+j} (B_{2+j})`: apply the
component of index `2 + j` of the map, then `ε`. -/
theorem pullbackCharacter_map_homotopyGroupOf (ε : I.homotopyGroup 0 →* ℂˣ) (f : B ⟶ I) (j : ℕ)
    (x : HomotopyGroup (Fin (2 + j)) (B.space (2 + j)) (B.base (2 + j))) :
    pullbackCharacter ε (toHomotopyCategory.map f) (B.homotopyGroupOf 0 j x) =
      ε (I.homotopyGroupOf 0 j (Hom.mapHomotopyGroup f (2 + j) (2 + j) x)) :=
  congrArg ε (Hom.homotopyGroupMap_of f 0 j x)

/-- On the class of a map of spectra `f : B ⟶ I`, the pulled back character is `ε ∘ π_0 f`,
computed with the homomorphism that `f` induces on the colimits of homotopy groups. -/
theorem pullbackCharacter_map (ε : I.homotopyGroup 0 →* ℂˣ) (f : B ⟶ I) (z : B.homotopyGroup 0) :
    pullbackCharacter ε (toHomotopyCategory.map f) z = ε (Hom.homotopyGroupMap f 0 z) :=
  rfl

/-- The character pulled back along the identity is the character itself: under the isomorphism
for `B = I` the identity of `I` goes to `ε`. -/
theorem pullbackCharacter_id (ε : I.homotopyGroup 0 →* ℂˣ) :
    pullbackCharacter ε (𝟙 (toHomotopyCategory.obj I)) = ε := by
  unfold pullbackCharacter
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Pulling back characters is compatible with composition in the homotopy category: this is the
naturality in `B` of the map `[B, I] → Hom (π_0 B, ℂˣ)`. -/
theorem pullbackCharacter_comp (ε : I.homotopyGroup 0 →* ℂˣ) (g : HomotopyClasses B B')
    (f : HomotopyClasses B' I) :
    pullbackCharacter ε (g ≫ f) =
      (pullbackCharacter ε f).comp ((hoHomotopyGroupCommGrp 0).map g).hom := by
  unfold pullbackCharacter
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- Pulling back a pulled back character: `(ε ∘ π_0 f) ∘ π_0 g = ε ∘ π_0 (g ≫ f)`. -/
theorem pullbackCharacter_pullbackCharacter (ε : I'.homotopyGroup 0 →* ℂˣ)
    (g : HomotopyClasses B I) (f : HomotopyClasses I I') :
    pullbackCharacter (pullbackCharacter ε f) g = pullbackCharacter ε (g ≫ f) := by
  unfold pullbackCharacter
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- For any character `ε` of `π_0 I`, pulling back is additive in the morphism: the sum of two
morphisms of `ho S` goes to the product of the two characters, because `π_0` is an additive
functor on `ho S`. -/
theorem pullbackCharacter_add (ε : I.homotopyGroup 0 →* ℂˣ) (f g : HomotopyClasses B I) :
    pullbackCharacter ε (f + g) = pullbackCharacter ε f * pullbackCharacter ε g :=
  MonoidHom.ext fun z =>
    (congrArg ε (hoHomotopyGroupCommGrp_map_add 0 f g z)).trans (map_mul ε _ _)

/-- The zero morphism of `ho S` pulls every character back to the trivial character. -/
theorem pullbackCharacter_zero (ε : I.homotopyGroup 0 →* ℂˣ) :
    pullbackCharacter ε (0 : HomotopyClasses B I) = 1 :=
  MonoidHom.ext fun z => (congrArg ε (hoHomotopyGroupCommGrp_map_zero
    (toHomotopyCategory.obj B) (toHomotopyCategory.obj I) 0 z)).trans (map_one ε)

/-- The opposite of a morphism of `ho S` pulls a character back to the inverse character. -/
theorem pullbackCharacter_neg (ε : I.homotopyGroup 0 →* ℂˣ) (f : HomotopyClasses B I) :
    pullbackCharacter ε (-f) = (pullbackCharacter ε f)⁻¹ :=
  MonoidHom.ext fun z => (congrArg ε (hoHomotopyGroupCommGrp_map_neg 0 f z)).trans (map_inv ε _)

/-- The universal property of `I_{ℂˣ}` only asks for bijections `[B, I] → Hom (π_0 B, ℂˣ)`: they
are then isomorphisms of groups. -/
theorem isBrownComenetzDual_iff_bijective (I : SequentialSpectrum.{u})
    (ε : I.homotopyGroup 0 →* ℂˣ) :
    IsBrownComenetzDual I ε ↔
      ∀ B : SequentialSpectrum.{u}, Function.Bijective (pullbackCharacter (B := B) ε) :=
  ⟨fun h B => (h B).1, fun h B => ⟨h B, pullbackCharacter_add ε⟩⟩

/-- The isomorphism of abelian groups `[B, I] ≃ Hom (π_0 B, ℂˣ)` of a spectrum with the universal
property of `I_{ℂˣ}`, the character group being written additively. -/
noncomputable def IsBrownComenetzDual.addEquiv {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) (B : SequentialSpectrum.{u}) :
    HomotopyClasses B I ≃+ Additive (B.homotopyGroup 0 →* ℂˣ) :=
  { Equiv.ofBijective (pullbackCharacter (B := B) ε) (h B).1 with
    map_add' := (h B).2 }

/-- The isomorphism `[B, I] ≃ Hom (π_0 B, ℂˣ)` sends a morphism `f` to the character
`ε ∘ π_0 f`. -/
theorem IsBrownComenetzDual.addEquiv_apply {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) (f : HomotopyClasses B I) :
    h.addEquiv B f = Additive.ofMul (pullbackCharacter ε f) :=
  rfl

/-- The isomorphism `[B, I] ≃ Hom (π_0 B, ℂˣ)` is natural in `B`. -/
theorem IsBrownComenetzDual.addEquiv_comp {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) (g : HomotopyClasses B B') (f : HomotopyClasses B' I) :
    h.addEquiv B (g ≫ f) = Additive.ofMul
      ((Additive.toMul (h.addEquiv B' f)).comp ((hoHomotopyGroupCommGrp 0).map g).hom) :=
  congrArg Additive.ofMul (pullbackCharacter_comp ε g f)

/-- The spectrum `I_{ℂˣ}` is determined up to a unique isomorphism of the homotopy category of
spectra: two spectra with the universal property are related by exactly one isomorphism in
`ho S` that matches their characters. -/
theorem IsBrownComenetzDual.existsUnique_iso {ε : I.homotopyGroup 0 →* ℂˣ}
    {ε' : I'.homotopyGroup 0 →* ℂˣ} (h : IsBrownComenetzDual I ε)
    (h' : IsBrownComenetzDual I' ε') :
    ∃! e : toHomotopyCategory.obj I ≅ toHomotopyCategory.obj I',
      pullbackCharacter ε' e.hom = ε := by
  obtain ⟨φ, hφ⟩ := (h' I).1.2 ε
  obtain ⟨ψ, hψ⟩ := (h I').1.2 ε'
  have h1 : φ ≫ ψ = 𝟙 _ := (h I).1.1 (by
    rw [← pullbackCharacter_pullbackCharacter, hψ, hφ, pullbackCharacter_id])
  have h2 : ψ ≫ φ = 𝟙 _ := (h' I').1.1 (by
    rw [← pullbackCharacter_pullbackCharacter, hφ, hψ, pullbackCharacter_id])
  refine ⟨⟨φ, ψ, h1, h2⟩, hφ, fun e he => Iso.ext ((h' I).1.1 ?_)⟩
  change pullbackCharacter ε' e.hom = pullbackCharacter ε' φ
  rw [he, hφ]

/-- The universal property is a property of the isomorphism class in the homotopy category: it
passes along an isomorphism `e` of `ho S`, the character being pulled back along `e⁻¹`. -/
theorem IsBrownComenetzDual.of_iso {ε : I.homotopyGroup 0 →* ℂˣ} (h : IsBrownComenetzDual I ε)
    (e : toHomotopyCategory.obj I ≅ toHomotopyCategory.obj I') :
    IsBrownComenetzDual I' (pullbackCharacter ε e.inv) := by
  rw [isBrownComenetzDual_iff_bijective]
  intro B
  have key : pullbackCharacter (B := B) (pullbackCharacter ε e.inv) =
      pullbackCharacter ε ∘ fun f : HomotopyClasses B I' => f ≫ e.inv :=
    funext fun f => pullbackCharacter_pullbackCharacter ε f e.inv
  rw [key]
  refine (h B).1.comp ⟨fun f g hfg => ?_, fun f => ⟨f ≫ e.hom, ?_⟩⟩
  · exact (cancel_mono e.inv).1 hfg
  · change (f ≫ e.hom) ≫ e.inv = f
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The character of `π_0` of the sphere spectrum that corresponds to an element `x` of `π_0 I`,
seen as a morphism from the sphere spectrum, takes the value `ε x` on the fundamental class. -/
theorem pullbackCharacter_sphereHomotopyClassesEquiv_symm (ε : I.homotopyGroup 0 →* ℂˣ)
    (x : I.homotopyGroup 0) :
    pullbackCharacter ε ((sphereHomotopyClassesEquiv I).symm x) sphereUnit = ε x := by
  have h := sphereHomotopyClassesEquiv_apply ((sphereHomotopyClassesEquiv I).symm x)
  rw [Equiv.apply_symm_apply] at h
  exact congrArg ε ((hoHomotopyGroup_map_apply 0 ((sphereHomotopyClassesEquiv I).symm x)
    sphereUnit).symm.trans h.symm)

/-- The group `π_0` of a spectrum with the universal property of `I_{ℂˣ}` is the character group
of `π_0` of the sphere spectrum: an element `x`, seen as a morphism from the sphere spectrum,
goes to its character, and these characters are all the characters, each obtained once. -/
theorem IsBrownComenetzDual.bijective_sphere {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) :
    Function.Bijective fun x : I.homotopyGroup 0 =>
      pullbackCharacter ε ((sphereHomotopyClassesEquiv I).symm x) :=
  (h sphereSpectrum).1.comp (sphereHomotopyClassesEquiv I).symm.bijective

/-- The character `ε` of a spectrum with the universal property of `I_{ℂˣ}` is not trivial. -/
theorem IsBrownComenetzDual.character_ne_one {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) : ε ≠ 1 := fun hε => by
  obtain ⟨χ, hχ⟩ := CommGroup.exists_character_ne_one (sphereSpectrum.{u}.homotopyGroup 0)
  obtain ⟨f, hf⟩ := (h sphereSpectrum).1.2 χ
  refine hχ (hf.symm.trans (MonoidHom.ext fun z => ?_))
  change ε _ = 1
  rw [hε]
  rfl

/-- The suspension of a spectrum with the universal property of `I_{ℂˣ}` has the same universal
property with `π_0` replaced by `π_1`: for every spectrum `B`, taking the induced map on `π_1`
and composing with the character `π_1 (I ∧ S¹) ≃ π_0 I → ℂˣ` is a bijection from `[B, I ∧ S¹]`
onto `Hom (π_1 B, ℂˣ)`. -/
theorem IsBrownComenetzDual.bijective_suspension {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) (B : SequentialSpectrum.{u}) :
    Function.Bijective fun f : HomotopyClasses B I.suspension =>
      (ε.comp (I.suspensionHomotopyGroupEquiv 0).symm.toMonoidHom).comp
        ((hoHomotopyGroupCommGrp (0 + 1)).map f).hom :=
  bijective_character_suspension I 0 ε (fun B => (h B).1) B

/-- The `n`-fold suspension `Σ^n I_{ℂˣ}` satisfies the universal property with `π_0` replaced by
`π_n`: it has a character `ε'` of `π_n` such that, for every spectrum `B`, the map
`f ↦ ε' ∘ π_n f` is a bijection from `[B, Σ^n I]` onto `Hom (π_n B, ℂˣ)`. -/
theorem IsBrownComenetzDual.exists_bijective_iterate_suspension {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) (n : ℕ) :
    ∃ ε' : (suspension^[n] I).homotopyGroup n →* ℂˣ, ∀ B : SequentialSpectrum.{u},
      Function.Bijective fun f : HomotopyClasses B (suspension^[n] I) =>
        ε'.comp ((hoHomotopyGroupCommGrp n).map f).hom :=
  exists_bijective_character_iterate_suspension n I 0 ε (fun B => (h B).1) n (zero_add _).symm

/-- The homotopy groups of `I_{ℂˣ}` in the degrees `-j ≤ 0` are the character groups of the
homotopy groups of the sphere spectrum: `π_{-j} I ≃ Hom (π_j S, ℂˣ)`, an isomorphism of groups. -/
theorem IsBrownComenetzDual.nonempty_mulEquiv_homotopyGroup_neg {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) (j : ℕ) :
    Nonempty (I.homotopyGroup (-(j : ℤ)) ≃* (sphereSpectrum.{u}.homotopyGroup j →* ℂˣ)) :=
  nonempty_mulEquiv_homotopyGroup_neg_character I ε (fun B => (h B).1) j

/-- The homotopy groups of `I_{ℂˣ}` in positive degrees are trivial: `π_i I` is the character
group of `π_{-i}` of the sphere spectrum, which has no homotopy in negative degrees. -/
theorem IsBrownComenetzDual.subsingleton_homotopyGroup_of_pos {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) (i : ℤ) (hi : 0 < i) : Subsingleton (I.homotopyGroup i) :=
  subsingleton_homotopyGroup_of_pos_of_character I ε (fun B => (h B).1.1) i hi

/-- The character `ε` of a spectrum with the universal property of `I_{ℂˣ}` is injective: an
element of `π_0 I` is a character of `π_0` of the sphere spectrum, and this group is generated
by the class of the identity, so the character is determined by its value `ε x` on the
generator. -/
theorem IsBrownComenetzDual.injective_character {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) : Function.Injective ε :=
  injective_character_of_sphereUnit I ε (h sphereSpectrum).1.1

/-- The character `ε` of a spectrum with the universal property of `I_{ℂˣ}` is an isomorphism
`π_0 I ≃ ℂˣ`: the group `π_0` of the sphere spectrum is infinite cyclic on the class of the
identity, so it has a character with any given value on that class. -/
theorem IsBrownComenetzDual.bijective_character {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) : Function.Bijective ε := by
  refine ⟨h.injective_character, fun c => ?_⟩
  have he : sphereHomotopyGroupZeroEquiv.{u}.symm sphereUnit = Multiplicative.ofAdd 1 :=
    sphereHomotopyGroupZeroEquiv.symm_apply_eq.2 (zpow_one _).symm
  obtain ⟨φ, hφ⟩ := (h sphereSpectrum).1.2
    ((zpowersHom ℂˣ c).comp sphereHomotopyGroupZeroEquiv.{u}.symm.toMonoidHom)
  refine ⟨sphereHomotopyClassesEquiv I φ, ?_⟩
  rw [← pullbackCharacter_sphereHomotopyClassesEquiv_symm, Equiv.symm_apply_apply, hφ]
  change zpowersHom ℂˣ c (sphereHomotopyGroupZeroEquiv.{u}.symm sphereUnit) = c
  rw [he]
  exact zpow_one c

/-- A spectrum with the universal property of `I_{ℂˣ}` detects the characters of `π_0` of the
sphere spectrum: there are two different morphisms from the sphere spectrum to it in `ho S`. -/
theorem IsBrownComenetzDual.exists_ne {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) :
    ∃ f g : HomotopyClasses sphereSpectrum.{u} I, f ≠ g := by
  obtain ⟨χ, hχ⟩ := CommGroup.exists_character_ne_one (sphereSpectrum.{u}.homotopyGroup 0)
  obtain ⟨f, hf⟩ := (h sphereSpectrum).1.2 χ
  exact ⟨f, 0, fun hfg => hχ (by rw [← hf, hfg, pullbackCharacter_zero])⟩

/-- The point spectrum is not a Brown–Comenetz-type dual, whatever the character: there is only
one morphism from the sphere spectrum to it in `ho S`, but `π_0` of the sphere spectrum has a
nontrivial character. -/
theorem not_isBrownComenetzDual_point (ε : point.{u}.homotopyGroup 0 →* ℂˣ) :
    ¬ IsBrownComenetzDual point.{u} ε := fun h => by
  obtain ⟨f, g, hfg⟩ := h.exists_ne
  exact hfg (pointIsTerminalHo.hom_ext f g)

/-- A spectrum with the universal property of `I_{ℂˣ}` is not isomorphic to the point spectrum
in the homotopy category: it is not weakly contractible. -/
theorem IsBrownComenetzDual.isEmpty_iso_point {ε : I.homotopyGroup 0 →* ℂˣ}
    (h : IsBrownComenetzDual I ε) :
    IsEmpty (toHomotopyCategory.obj I ≅ toHomotopyCategory.obj point.{u}) :=
  ⟨fun e => not_isBrownComenetzDual_point _ (h.of_iso e)⟩

end SequentialSpectrum
